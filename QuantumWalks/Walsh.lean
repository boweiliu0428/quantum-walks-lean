module

public import QuantumWalks.Blocks

@[expose] public section

namespace QuantumWalks.Mixing

def zBit : (n : ℕ) → Frequency n → Bool
  | 0, y => y.val.testBit 4
  | n+1, (y,_,_) => zBit n y

private theorem code_bound (n : ℕ) (y : Frequency n) : code n y < 2^(2*n+5) := by
  induction n with
  | zero => exact y.isLt
  | succ n ih =>
    rcases y with ⟨y,e,f⟩
    have := ih y
    change code n y + _ < _
    rw [show 2*(n+1)+5 = 2*n+5+2 by omega, pow_add (2:ℕ) (2*n+5) 2]
    cases e <;> cases f <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem code_z (n : ℕ) (y : Frequency n) : (code n y).testBit 4 = zBit n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases y with ⟨y,e,f⟩
    change (code n y + 2^(2*n+5)*_).testBit 4 = zBit n y
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (code_bound n y), ite_eq_left (by omega : 4 < 2*n+5)]
    exact ih y

def seedChar (y x : Fin 32) : ℤ :=
  sign (((List.range 5).filter (fun i => x.val.testBit i && y.val.testBit i)).length % 2 == 1)

def four (e f : Bool) (a b c d : ℤ) := a+sign e*b+sign f*c+sign e*sign f*d

/-- Unnormalised Walsh transform, summing one coordinate pair at a time. -/
def walsh : (n : ℕ) → (Frequency n → ℤ) → Frequency n → ℤ
  | 0, F, y => ((List.finRange 32).map (fun x => seedChar y x * F x)).sum
  | n+1, F, (y,e,f) =>
    four e f (walsh n (fun x => F (x,false,false)) y)
      (walsh n (fun x => F (x,true,false)) y)
      (walsh n (fun x => F (x,false,true)) y)
      (walsh n (fun x => F (x,true,true)) y)

theorem walsh_add (n : ℕ) (F G : Frequency n → ℤ) (y : Frequency n) :
    walsh n (fun x => F x+G x) y = walsh n F y + walsh n G y := by
  induction n with
  | zero => simp [walsh,mul_add]
  | succ n ih =>
    rcases y with ⟨y,e,f⟩
    simp only [walsh,ih,four]; ring

theorem walsh_neg (n : ℕ) (F : Frequency n → ℤ) (y : Frequency n) :
    walsh n (fun x => -F x) y = -walsh n F y := by
  induction n with
  | zero =>
    simp only [walsh,mul_neg]
    generalize List.finRange 32 = l
    induction l <;> simp [*,add_comm]
  | succ n ih =>
    rcases y with ⟨y,e,f⟩
    simp only [walsh,ih,four]; ring

theorem walsh_zero (n : ℕ) (y : Frequency n) : walsh n (fun _ => 0) y = 0 := by
  have h := walsh_neg n (fun _ => 0) y
  simp at h; omega

def phase (n : ℕ) (r : Bool) (x : Frequency n) : ℤ :=
  sign (xor (quadraticSign n x) (r && zBit n x))

def selector (n : ℕ) (r : Bool) (x : Frequency n) : ℤ :=
  if phase n r x = 1 then 1 else 0

private theorem phase_next (n : ℕ) (r : Bool) (x : Frequency n) (a b : Bool) :
    phase (n+1) r (x,a,b) = if a && b then -phase n r x else phase n r x := by
  cases a <;> cases b <;> cases h : quadraticSign n x <;> cases r <;> cases h' : zBit n x <;>
    simp [phase,quadraticSign,zBit,h,h',sign]

private theorem zero_code_next (n : ℕ) (y : Frequency n) (e f : Bool) :
    (code (n+1) (y,e,f)=0) ↔ code n y=0 ∧ e=false ∧ f=false := by
  cases e <;> cases f <;> simp [code]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem seed_transforms :
    (∀ y, walsh 0 (fun _ => 1) y = if code 0 y=0 then 32 else 0) ∧
    (∀ y r, walsh 0 (phase 0 r) y =
      if zBit 0 y = r then 8*sign (quadraticSign 0 y) else 0) := by
  constructor
  · intro y; change Fin 32 at y; fin_cases y <;> decide +kernel
  · intro y r; change Fin 32 at y; cases r <;> fin_cases y <;> decide +kernel

theorem walsh_one (n : ℕ) (y : Frequency n) :
    walsh n (fun _ => 1) y = if code n y=0 then 32*(4:ℤ)^n else 0 := by
  induction n with
  | zero => simpa using seed_transforms.1 y
  | succ n ih =>
    rcases y with ⟨y,e,f⟩
    simp only [walsh,ih,zero_code_next,four,pow_succ]
    cases e <;> cases f <;> by_cases h : code n y=0 <;> simp [h,sign]
    ring

theorem walsh_phase (n : ℕ) (r : Bool) (y : Frequency n) :
    walsh n (phase n r) y = if zBit n y=r then 8*2^n*sign (quadraticSign n y) else 0 := by
  induction n with
  | zero => simpa using seed_transforms.2 y r
  | succ n ih =>
    rcases y with ⟨y,e,f⟩
    simp only [walsh,phase_next,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,
      ite_true,walsh_neg,ih,zBit,quadraticSign,four,pow_succ]
    cases e <;> cases f <;> cases h : quadraticSign n y <;> by_cases h' : zBit n y=r <;>
      simp [h',sign] <;> ring

theorem walsh_selector (n : ℕ) (r : Bool) (y : Frequency n) :
    walsh n (selector n r) y =
      (if code n y=0 then 16*4^n else 0) +
      (if zBit n y=r then 4*2^n*sign (quadraticSign n y) else 0) := by
  have h (x : Frequency n) : selector n r x + selector n r x = 1+phase n r x := by
    unfold selector phase
    cases xor (quadraticSign n x) (r && zBit n x) <;> decide
  have H := congrArg (fun F => walsh n F y) (funext h)
  simp only [walsh_add,walsh_one,walsh_phase] at H
  split_ifs at * <;> nlinarith

end QuantumWalks.Mixing
