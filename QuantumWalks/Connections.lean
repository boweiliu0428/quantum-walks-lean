module

public import QuantumWalks.Walsh
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

namespace QuantumWalks.Mixing
inductive Channel | first | second | cross
  deriving DecidableEq

def Channel.mask : Channel → ℕ
  | .first => 0x2dc4d3c4
  | .second => 0x74846e20
  | .cross => 0xd6fd49f9

def Channel.entry (i : Channel) (p : Block) := match i with
  | .first => p.a
  | .second => p.c
  | .cross => p.b

/-- The three indicator functions of the graph, in spatial coordinates. -/
def connection : (n : ℕ) → Channel → Frequency n → ℤ
  | 0, i, y => if i.mask.testBit y.val then 1 else 0
  | n+1, i, (y,false,false) => connection n i y
  | n+1, i, (y,true,false) => selector n (i == .cross) y
  | n+1, i, (y,false,true) => selector n (!(i == .cross)) y
  | _+1, _, (_,true,true) => 0

theorem connection_binary (n : ℕ) (i : Channel) (x : Frequency n) :
    connection n i x=0 ∨ connection n i x=1 := by
  induction n with
  | zero => simp [connection]
  | succ n ih =>
    rcases x with ⟨y,e,f⟩
    cases e <;> cases f <;> simp only [connection]
    · exact ih y
    · unfold selector; split <;> simp
    · unfold selector; split <;> simp
    · simp

set_option maxRecDepth 100000 in
private theorem seed_connection (y : Fin 32) (i : Channel) :
    walsh 0 (connection 0 i) y = i.entry (seed y) := by
  cases i <;> fin_cases y <;> decide +kernel

/-- The recursively certified integers are the Walsh transforms of the
actual zero-one connection indicators. -/
theorem connection_transform (n : ℕ) (i : Channel) (y : Frequency n) :
    walsh n (connection n i) y = i.entry (block n y) := by
  induction n with
  | zero => exact seed_connection y i
  | succ n ih =>
    rcases y with ⟨y,e,f⟩
    have pow4 : (4:ℤ)^n = (2^n)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    simp only [walsh,connection,ih,walsh_zero,walsh_selector,block,code_z]
    cases i <;> cases hz : zBit n y <;> by_cases hy : code n y=0 <;>
      simp [four,orient,Channel.entry,lift,Block.shift,hy,pow4] <;> ring

def origin : (n : ℕ) → Frequency n
  | 0 => (0 : Fin 32)
  | n+1 => (origin n,false,false)

def plus : (n : ℕ) → Frequency n → Frequency n → Frequency n
  | 0, x, y => ⟨(x.val ^^^ y.val)%32,Nat.mod_lt _ (by decide)⟩
  | n+1, (x,e,f), (y,g,h) => (plus n x y,xor e g,xor f h)

theorem plus_comm (n : ℕ) (x y : Frequency n) : plus n x y = plus n y x := by
  induction n with
  | zero => simp [plus,Nat.xor_comm]; rfl
  | succ n ih =>
    rcases x with ⟨x,e,f⟩; rcases y with ⟨y,g,h⟩
    simp [plus,ih x y,Bool.xor_comm]; rfl

theorem plus_self (n : ℕ) (x : Frequency n) : plus n x x = origin n := by
  induction n with
  | zero => apply Fin.ext; simp [plus,origin]
  | succ n ih => rcases x with ⟨y,e,f⟩; simp [plus,origin,ih]; rfl

theorem origin_values (n : ℕ) : connection n .first (origin n)=0 ∧
    connection n .second (origin n)=0 ∧ connection n .cross (origin n)=1 := by
  induction n with
  | zero => decide
  | succ n ih => exact ih

def channel (a b : Bool) : Channel :=
  if a=b then (if a then .second else .first) else .cross

def graph (n : ℕ) : SimpleGraph (Bool × Frequency n) where
  Adj x y := connection n (channel x.1 y.1) (plus n x.2 y.2) = 1
  symm := by
    constructor
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    cases a <;> cases b <;> simpa [channel,plus_comm n y x] using h
  loopless := by
    constructor
    rintro ⟨a,x⟩
    cases a <;> simp [channel,plus_self,(origin_values n).1,(origin_values n).2.1]

end QuantumWalks.Mixing
