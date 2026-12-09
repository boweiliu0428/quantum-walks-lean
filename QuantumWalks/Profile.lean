module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Tactic

@[expose] public section

namespace QuantumWalks.Transfer
noncomputable section
open Complex NormedSpace Matrix
open scoped Matrix.Norms.Operator

def profile (d i : ℕ) (z : ℂ) := Complex.cos z ^ (d-i) * (-I * Complex.sin z)^i

theorem profile_deriv (d i : ℕ) (hi : i ≤ d) (z : ℂ) :
    HasDerivAt (profile d i)
      (-I * (((d-i:ℕ):ℂ)*profile d (i+1) z + (i:ℂ)*profile d (i-1) z)) z := by
  have h := ((Complex.hasDerivAt_cos z).pow (d-i)).mul
    (((Complex.hasDerivAt_sin z).const_mul (-I)).pow i)
  apply h.congr_deriv
  unfold profile
  rcases i with _|i
  · cases d with
    | zero => simp
    | succ d =>
      simp [pow_succ]
      ring_nf
      simp [Complex.I_sq]; ring
  · by_cases he : i+1=d
    · subst d
      simp [pow_succ]
      ring
    · have H : d-(i+1) = d-(i+1+1)+1 := by omega
      have H' : d-i=(d-(i+1))+1 := by omega
      have H'' : d-(i+1)-1=d-(i+1+1) := by omega
      simp only [Nat.succ_sub_one,H'',H',pow_succ,Nat.cast_succ]
      simp only [Pi.pow_apply,Pi.mul_apply]
      ring_nf
      simp

/-- Uniqueness for F' = MF, using the matrix exponential as integrating factor. -/
theorem matrix_solution {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (F : ℂ → Matrix V V ℂ)
    (h : ∀ z, HasDerivAt F (M*F z) z) (z : ℂ) :
    exp (z • M) * F 0 = F z := by
  let G (u : ℂ) := exp (u • (-M)) * F u
  have hd (u : ℂ) : HasDerivAt G 0 u := by
    have H := (hasDerivAt_exp_smul_const (-M) u).mul (h u)
    apply H.congr_deriv
    simp [Matrix.mul_assoc]
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) z 0
  change exp (z • (-M)) * F z = exp ((0:ℂ) • (-M)) * F 0 at hc
  simp only [zero_smul,NormedSpace.exp_zero,Matrix.one_mul] at hc
  rw [← hc, ← Matrix.mul_assoc, smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (z • M)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero,Matrix.one_mul]

end
end QuantumWalks.Transfer
