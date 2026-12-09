module

public import Mathlib.Tactic

@[expose] public section

namespace QuantumWalks.Mixing

structure Block where
  a : ℤ
  c : ℤ
  b : ℤ
deriving DecidableEq

def Block.tr (p : Block) := p.a + p.c
def Block.disc (p : Block) := (p.a - p.c)^2 + 4*p.b^2
def Block.shift (p : Block) (g h : ℤ) : Block := ⟨p.a+g, p.c+g, p.b+h⟩

def sign (v : Bool) : ℤ := if v then -1 else 1
theorem sign_sq (v : Bool) : sign v ^ 2 = 1 := by cases v <;> decide
theorem sign_odd (v : Bool) : sign v % 2 = 1 := by cases v <;> decide

/-- The active Walsh coefficient is q times a sign. Both coefficients
also receive q² times the indicator of the trivial parent character. -/
def lift (p : Block) (m u : ℤ) (s e f : Bool) : Block :=
  let q := 4*m
  let l := q*u*(sign e + sign f)
  p.shift (q*(sign s * sign e + l)) (q*(sign s * sign f + l))

def signature (q : ℤ) (p : Block) := (p.tr % (4*q), p.disc % (16*q))

private theorem trace_form (p : Block) (m u : ℤ) (s e f : Bool) :
    ∃ k : ℤ, (lift p m u s e f).tr =
      p.tr + 8*m*(sign s * sign e + 4*k) := by
  use m*u*(sign e + sign f)
  unfold lift Block.tr Block.shift
  ring

private theorem disc_form (p : Block) (m u : ℤ) (s e f : Bool) :
    ∃ k : ℤ, (lift p m u s e f).disc =
      p.disc + 32*m*(p.b * sign s * sign f + 2*m + 4*k) := by
  let v := m*u*(sign e + sign f)
  use p.b*v + 4*m*(sign s*sign f)*v + 8*m*v^2
  unfold lift Block.disc Block.shift
  dsimp [v]
  ring_nf
  simp only [sign_sq]
  ring

private theorem residue_parent {x y q u v : ℤ} (hu : u%2=1) (hv : v%2=1)
    (h : x+q*u ≡ y+q*v [ZMOD 4*q]) : x ≡ y [ZMOD 2*q] := by
  apply Int.ModEq.of_dvd (show 2*q ∣ 4*q from ⟨2, by ring⟩) at h
  have h' : u ≡ v [ZMOD 2] := hu.trans hv.symm
  have h'' := h'.mul_left' (c := q)
  rw [mul_comm q 2] at h''
  exact h''.add_right_cancel h

private theorem residue_digit {x q u v : ℤ} (hq : q ≠ 0)
    (h : x+q*u ≡ x+q*v [ZMOD 4*q]) : u%4 = v%4 := by
  rw [mul_comm 4 q] at h
  exact Int.ModEq.mul_left_cancel' hq (Int.ModEq.add_left_cancel' x h)

/-- Equality of child signatures recovers the old signature. -/
theorem parents {p r : Block} (m u v : ℤ) (s e f t g h : Bool)
    (hb : p.b%2=1) (hc : r.b%2=1)
    (hh : signature (8*m) (lift p m u s e f) = signature (8*m) (lift r m v t g h)) :
    signature (4*m) p = signature (4*m) r := by
  obtain ⟨i, hi⟩ := trace_form p m u s e f
  obtain ⟨j, hj⟩ := trace_form r m v t g h
  obtain ⟨k, hk⟩ := disc_form p m u s e f
  obtain ⟨l, hl⟩ := disc_form r m v t g h
  have ht := congrArg Prod.fst hh
  have hd := congrArg Prod.snd hh
  change _ % (4*(8*m)) = _ % (4*(8*m)) at ht
  change _ % (16*(8*m)) = _ % (16*(8*m)) at hd
  simp only [hi, hj, hk, hl] at ht hd
  rw [show 16*(8*m) = 4*(32*m) by ring] at hd
  unfold signature
  rw [show 4*(4*m) = 2*(8*m) by ring, show 16*(4*m) = 2*(32*m) by ring]
  apply Prod.ext
  · apply residue_parent _ _ ht <;> simp [Int.add_emod, Int.mul_emod, sign_odd]
  · apply residue_parent _ _ hd <;> simp [Int.add_emod, Int.mul_emod, sign_odd, hb, hc]

/-- For one parent the next two residue bits recover the two new signs. -/
theorem siblings {p : Block} {m : ℤ} (hm : 0 < m) (u : ℤ) (s e f g h : Bool)
    (hb : p.b%2=1)
    (hh : signature (8*m) (lift p m u s e f) = signature (8*m) (lift p m u s g h)) :
    (e,f) = (g,h) := by
  obtain ⟨i, hi⟩ := trace_form p m u s e f
  obtain ⟨j, hj⟩ := trace_form p m u s g h
  obtain ⟨k, hk⟩ := disc_form p m u s e f
  obtain ⟨l, hl⟩ := disc_form p m u s g h
  have ht := congrArg Prod.fst hh
  have hd := congrArg Prod.snd hh
  simp only [signature, hi, hj, hk, hl] at ht hd
  rw [show 16*(8*m) = 4*(32*m) by ring] at hd
  have he := residue_digit (by omega : 8*m ≠ 0) ht
  have hf := residue_digit (by omega : 32*m ≠ 0) hd
  apply Prod.ext
  · cases s <;> cases e <;> cases g <;> norm_num [sign] at he <;> rfl
  · cases s <;> cases f <;> cases h <;> norm_num [sign] at hf <;> first | rfl | omega

def seedCoeff (mask : ℕ) (y : Fin 32) : ℤ :=
  ((List.range 32).map fun x =>
    if mask.testBit x then sign (((List.range 5).filter
      (fun i => x.testBit i && y.val.testBit i)).length % 2 == 1) else 0).sum

def seed (y : Fin 32) : Block :=
  ⟨seedCoeff 0x2dc4d3c4 y, seedCoeff 0x74846e20 y, seedCoeff 0xd6fd49f9 y⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seedCertificate :
    ((List.ofFn fun y => signature 4 (seed y)).Nodup) ∧
    (∀ y, (seed y).a % 2 = 1 ∧ (seed y).c % 2 = 0 ∧ (seed y).b % 2 = 1) := by
  decide +kernel

end QuantumWalks.Mixing
