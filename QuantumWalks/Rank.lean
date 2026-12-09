module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.Tactic

@[expose] public section

namespace QuantumWalks.Mixing

open Matrix
/-- Matrix of average probabilities repeated over two equal layers. -/
noncomputable def layerMatrix {V : Type*} (rho k : ℝ) : Matrix (Fin 2 × V) (Fin 2 × V) ℝ :=
  fun x y => if x.1=y.1 then (1+rho)/k else (1-rho)/k

theorem layerMatrix_rank {V : Type*} [Fintype V] [Nonempty V]
    (rho k : ℝ) (hr : rho ≠ 0) (hk : k ≠ 0) :
    (layerMatrix (V := V) rho k).rank = 2 := by
  classical
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![(1+rho)/k,(1-rho)/k;(1-rho)/k,(1+rho)/k]
  have hd : C.det ≠ 0 := by
    change (!![_,_;_,_] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0
    rw [Matrix.det_fin_two]; simp
    field_simp
    intro H
    apply hr
    nlinarith
  have hc : C.rank = 2 := by
    have := Matrix.rank_mul_eq_left_of_det_ne_zero C (1 : Matrix (Fin 2) (Fin 2) ℝ) hd
    simpa using this
  have hf (x y : Fin 2) : C x y = if x=y then (1+rho)/k else (1-rho)/k := by
    fin_cases x <;> fin_cases y <;> rfl
  have hM : layerMatrix (V := V) rho k = C.submatrix Prod.fst Prod.fst := by
    ext x y; exact (hf x.1 y.1).symm
  have hu := C.rank_submatrix_le (Prod.fst : Fin 2 × V → Fin 2) (Prod.fst : Fin 2 × V → Fin 2)
  let incl : Fin 2 → Fin 2 × V := fun i => (i,Classical.choice inferInstance)
  have hl := (layerMatrix (V := V) rho k).rank_submatrix_le incl incl
  have hsub : (layerMatrix rho k).submatrix incl incl = C := by
    ext x y; exact (hf x y).symm
  rw [hsub,hc] at hl
  rw [← hM,hc] at hu
  omega

end QuantumWalks.Mixing
