module

public import QuantumWalks.Residues
public import Mathlib.Data.List.FinRange
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

namespace QuantumWalks.Mixing

def Frequency : ℕ → Type
  | 0 => Fin 32
  | n+1 => Frequency n × Bool × Bool

def code : (n : ℕ) → Frequency n → ℕ
  | 0, y => y.val
  | n+1, (y,e,f) => code n y + 2^(2*n+5)*(e.toNat + 2*f.toNat)

def quadraticSign : (n : ℕ) → Frequency n → Bool
  | 0, y => xor (y.val.testBit 0 && y.val.testBit 1) (y.val.testBit 2 && y.val.testBit 3)
  | n+1, (y,e,f) => xor (quadraticSign n y) (e && f)

def orient (z : Bool) (v : Bool × Bool) := if z then v.swap else v

theorem orient_inj (z : Bool) : Function.Injective (orient z) := by
  cases z <;> intro x y h
  · exact h
  · exact congrArg Prod.swap h

def block : (n : ℕ) → Frequency n → Block
  | 0, y => seed y
  | n+1, (y,e,f) =>
    let v := orient ((code n y).testBit 4) (e,f)
    lift (block n y) (2^n) (if code n y = 0 then 1 else 0)
      (quadraticSign n y) v.1 v.2

theorem block_parity (n : ℕ) (y : Frequency n) :
    (block n y).a%2=1 ∧ (block n y).c%2=0 ∧ (block n y).b%2=1 := by
  induction n with
  | zero => exact seedCertificate.2 y
  | succ n ih =>
    rcases y with ⟨y,e,f⟩
    obtain ⟨ha,hc,hb⟩ := ih y
    simp [block, lift, Block.shift, Int.add_emod, Int.mul_emod, ha,hb,hc]

theorem signature_injective (n : ℕ) :
    Function.Injective (fun y => signature (4*2^n) (block n y)) := by
  induction n with
  | zero =>
    change Function.Injective (fun y : Fin 32 => signature (4*2^0) (seed y))
    simpa using List.nodup_ofFn.mp seedCertificate.1
  | succ n ih =>
    rintro ⟨y,e,f⟩ ⟨z,g,h⟩ heq
    rw [show (4:ℤ)*2^(n+1)=8*2^n by ring] at heq
    have hp := parents _ _ _ _ _ _ _ _ _ (block_parity n y).2.2 (block_parity n z).2.2 heq
    have hy := ih hp
    subst z
    have hc := siblings (by positivity : (0:ℤ)<2^n) _ _ _ _ _ _ (block_parity n y).2.2 heq
    have hv := orient_inj ((code n y).testBit 4) hc
    exact congrArg (Prod.mk y) hv

private theorem odd_square_mod_eight (x : ℤ) (h : x%2=1) : x^2 % 8 = 1 := by
  rw [sq, Int.mul_emod]
  have hx : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
  rcases hx with h|h|h|h <;> rw [h] <;> decide

theorem nonsquare (n : ℕ) (y : Frequency n) : ¬ IsSquare (block n y).disc := by
  let p := block n y
  obtain ⟨ha,hc,hb⟩ := block_parity n y
  change p.a%2 = 1 at ha
  change p.c%2 = 0 at hc
  change p.b%2 = 1 at hb
  have hd : p.disc % 8 = 5 := by
    unfold Block.disc
    rw [Int.add_emod, odd_square_mod_eight _ (by omega), Int.mul_emod, odd_square_mod_eight _ hb]
    decide
  change ¬ IsSquare p.disc
  rintro ⟨r,hr⟩
  rw [hr,Int.mul_emod] at hd
  have : r%8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have : 0 ≤ r%8 := Int.emod_nonneg _ (by decide)
  interval_cases r%8 <;> norm_num at hd

/-- x is twice an eigenvalue of the specified 2 by 2 block. -/
def Root (p : Block) (x : ℝ) := (x - p.tr)^2 = p.disc

theorem shared_root {n : ℕ} {y z : Frequency n} {x : ℝ}
    (hy : Root (block n y) x) (hz : Root (block n z) x) : y=z := by
  let p := block n y
  let r := block n z
  change (x-(p.tr:ℝ))^2 = (p.disc:ℝ) at hy
  change (x-(r.tr:ℝ))^2 = (r.disc:ℝ) at hz
  by_cases h : p.tr = r.tr
  · have hd : p.disc = r.disc := by exact_mod_cast (hy.symm.trans (h ▸ hz) : (p.disc:ℝ) = r.disc)
    apply signature_injective n
    change signature _ p = signature _ r
    simp [signature,h,hd]
  · let q : ℚ := ((p.disc:ℚ)-r.disc-(p.tr:ℚ)^2+(r.tr:ℚ)^2)/(2*((r.tr:ℚ)-p.tr))
    have hne : (r.tr:ℝ) ≠ p.tr := by exact_mod_cast Ne.symm h
    have hq : (q:ℝ)=x := by
      dsimp [q]; push_cast
      apply (div_eq_iff (by exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))).2
      nlinarith [hy,hz]
    have hs : IsSquare (p.disc:ℚ) := by
      use q-p.tr
      apply Rat.cast_injective (α := ℝ)
      push_cast
      rw [hq]
      nlinarith [hy]
    exact (nonsquare n y (Rat.isSquare_intCast_iff.mp hs)).elim

end QuantumWalks.Mixing
