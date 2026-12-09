module

public import QuantumWalks.Mixing
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

namespace QuantumWalks.Mixing
open Matrix Module.End

/-- Every displayed eigenvalue occurs in the actual adjacency matrix. -/
theorem eigenmode (n : ℕ) (i : Mode n) :
    HasEigenvalue (adjacency n).mulVecLin (lam n i) := by
  classical
  let x := origin n
  have hdiag : projector (block n i.1) i.2 false false +
      projector (block n i.1) i.2 true true = 1 := by
    simp [projector]; ring
  have hchar : (char n i.1 x:ℝ)^2=1 := by exact_mod_cast char_sq n i.1 x
  have hN : (Fintype.card (Frequency n):ℝ)≠0 := by positivity
  have hsum : E n i (false,x) (false,x) + E n i (true,x) (true,x) ≠ 0 := by
    unfold E
    rw [← sq,hchar,one_mul,one_mul,← add_div,hdiag]
    exact div_ne_zero one_ne_zero hN
  have hv : ∃ v : Vert n, (E n i).col v ≠ 0 := by
    by_contra! H
    have h1 := congrFun (H (false,x)) (false,x)
    have h2 := congrFun (H (true,x)) (true,x)
    exact hsum (by simpa using congrArg₂ (·+·) h1 h2)
  obtain ⟨v,hv⟩ := hv
  apply hasEigenvalue_of_hasEigenvector (x := (E n i).col v)
  apply hasEigenvector_iff.mpr
  refine ⟨mem_eigenspace_iff.mpr ?_,hv⟩
  have H := congrArg (fun M : Matrix (Vert n) (Vert n) ℝ => M.col v) (resolution_action n i)
  exact H

/-- There are as many distinct adjacency eigenvalues as vertices. -/
theorem simple_spectrum (n : ℕ) :
    Fintype.card (Mode n) = Fintype.card (Vert n) ∧ Function.Injective (lam n) ∧
    ∀ i, HasEigenvalue (adjacency n).mulVecLin (lam n i) := by
  refine ⟨?_,eigenvalue_injective n,eigenmode n⟩
  simp [Mode,Vert,Nat.mul_comm]

end QuantumWalks.Mixing
