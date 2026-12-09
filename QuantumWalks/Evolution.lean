module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Tactic

@[expose] public section

namespace QuantumWalks.Transfer

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem intertwine_pow (A : Matrix V V ℂ) (P : Matrix V W ℂ) (B : Matrix W W ℂ)
    (h : A * P = P * B) (n : ℕ) : A^n * P = P * B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]

/-- Intertwining of the generators gives intertwining of their continuous-time walks. -/
theorem intertwine_exp (A : Matrix V V ℂ) (P : Matrix V W ℂ) (B : Matrix W W ℂ)
    (h : A * P = P * B) (z : ℂ) : exp (z • A) * P = P * exp (z • B) := by
  have h' : (z • A) * P = P * (z • B) := by simp [Matrix.smul_mul,Matrix.mul_smul,h]
  let L := mulRightLinearMap V ℂ P
  let R := mulLeftLinearMap W ℂ P
  have hl := (exp_series_hasSum_exp' (𝕂 := ℂ) (z • A)).map L.toAddMonoidHom
    (show Continuous L from continuous_id.matrix_mul continuous_const)
  have hr := (exp_series_hasSum_exp' (𝕂 := ℂ) (z • B)).map R.toAddMonoidHom
    (show Continuous R from continuous_const.matrix_mul continuous_id)
  apply HasSum.unique hl
  convert hr using 1 <;> try rfl
  funext i
  change (((i.factorial : ℂ)⁻¹ • (z • A)^i) * P) = P * ((i.factorial:ℂ)⁻¹ • (z • B)^i)
  rw [Matrix.smul_mul,Matrix.mul_smul,intertwine_pow _ _ _ h']

/-- If the reduced walk swaps the two selected columns up to a phase,
the walk upstairs transfers between their images. -/
theorem transfer_of_reduction (A : Matrix V V ℂ) (P : Matrix V W ℂ) (B : Matrix W W ℂ)
    (h : A*P=P*B) (z phase : ℂ) (u v : W) (a b : V)
    (hu : P.col u = Pi.single a 1) (hv : P.col v = Pi.single b 1)
    (hwalk : (exp (z • B)).col u = phase • Pi.single v 1) :
    (exp (z • A)).col a = phase • Pi.single b 1 := by
  have H := congrArg (fun M : Matrix V W ℂ => M.col u) (intertwine_exp A P B h z)
  simp only [Matrix.col_mul_eq_mulVec_col,hu,hwalk,Matrix.mulVec_smul,Matrix.mulVec_single_one,hv] at H
  exact H

end QuantumWalks.Transfer
