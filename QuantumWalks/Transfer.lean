module

public import QuantumWalks.Distance
public import QuantumWalks.Profile

@[expose] public section

namespace QuantumWalks.Transfer
noncomputable section
open Complex NormedSpace Matrix
open scoped Matrix.Norms.Operator

noncomputable instance vertexDecidableEq (d : ℕ) : DecidableEq (Vertex d) := Classical.decEq _

private def slice (d : ℕ) (j : Fin (d+1)) : Matrix (Vertex d) (Vertex d) ℂ :=
  fun x _ => if x.1=j then weight d x.1 x.2 else 0

private def liftProfile (d : ℕ) (f : ℕ → ℂ) : Matrix (Vertex d) (Vertex d) ℂ :=
  ∑ j : Fin (d+1), f j • slice d j

private theorem lift_entry (d : ℕ) (f : ℕ → ℂ) (x v : Vertex d) :
    liftProfile d f x v = weight d x.1 x.2 * f x.1 := by
  simp [liftProfile,slice,Matrix.sum_apply,mul_ite,mul_comm]

private theorem lift_action {d : ℕ} (hd : 2≤d) (f : ℕ → ℂ) (x v : Vertex d) :
    ((network d).adjMatrix ℂ * liftProfile d f) x v =
      (scale d:ℂ)*weight d x.1 x.2*
        (((d-x.1.val:ℕ):ℂ)*f (x.1.val+1) + (x.1.val:ℂ)*f (x.1.val-1)) := by
  simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,lift_entry] using adjacency_profile hd x f

private def generator (d : ℕ) : Matrix (Vertex d) (Vertex d) ℂ :=
  (-I/(scale d:ℂ)) • (network d).adjMatrix ℂ

private def state (d : ℕ) (z : ℂ) := liftProfile d (fun j => profile d j z)

private theorem state_deriv {d : ℕ} (hd : 2≤d) (z : ℂ) :
    HasDerivAt (state d) (generator d * state d z) z := by
  classical
  have hs : (scale d:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos (Nat.clog 2 (5*d))))
  have H (j : Fin (d+1)) := (profile_deriv d j (by omega) z).smul_const (slice d j)
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => H j)).congr_deriv
  ext x v
  change liftProfile d (fun j => -I * (((d-j:ℕ):ℂ)*profile d (j+1) z+(j:ℂ)*profile d (j-1) z)) x v = _
  rw [lift_entry]
  unfold generator state
  rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,lift_action hd]
  field_simp

private theorem initial {d : ℕ} (hd : 2≤d) (v : Vertex d) : (state d 0).col v =
    (scale d:ℂ) • Pi.single (source d hd).vertex 1 := by
  classical
  funext x
  simp only [Matrix.col_apply,state,lift_entry]
  by_cases hx : x=(source d hd).vertex
  · subst x
    simp [profile,(source d hd).level,end_weight hd _ (Or.inl (source d hd).level)]
  · have h : x.1.val ≠ 0 := fun h => hx ((source d hd).unique_at x h)
    simp [profile,h,hx,Pi.single_eq_of_ne]

private theorem final_state {d : ℕ} (hd : 2≤d) (v : Vertex d) :
    (state d ((Real.pi:ℂ)/2)).col v =
      (scale d:ℂ) • ((-I)^d • Pi.single (sink d hd).vertex 1) := by
  classical
  funext x
  simp only [Matrix.col_apply,state,lift_entry]
  by_cases hx : x=(sink d hd).vertex
  · subst x
    simp [profile,(sink d hd).level,end_weight hd _ (Or.inr (sink d hd).level)]
  · have h : x.1.val≠d := fun h => hx ((sink d hd).unique_at x h)
    have hh : d-x.1.val≠0 := by have := x.1.isLt; omega
    simp [profile,hh,hx,Pi.single_eq_of_ne]

/-- The entire column of the complex adjacency exponential at the transfer time. -/
theorem perfect_transfer {d : ℕ} (hd : 2≤d) :
    (exp ((-(Real.pi:ℂ)*I/(2*scale d)) • (network d).adjMatrix ℂ)).col (source d hd).vertex =
      (-I)^d • Pi.single (sink d hd).vertex 1 := by
  classical
  have h := matrix_solution (generator d) (state d) (state_deriv hd) ((Real.pi:ℂ)/2)
  have hh := congrArg (fun M : Matrix (Vertex d) (Vertex d) ℂ => M.col (source d hd).vertex) h
  simp only [Matrix.col_mul_eq_mulVec_col,initial hd,final_state hd,Matrix.mulVec_smul,
    Matrix.mulVec_single_one] at hh
  have hs : (scale d:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos (Nat.clog 2 (5*d))))
  have he : ((Real.pi:ℂ)/2) • generator d = (-(Real.pi:ℂ)*I/(2*scale d)) • (network d).adjMatrix ℂ := by
    unfold generator
    rw [smul_smul]; congr 1; ring
  rw [he] at hh
  funext x
  exact mul_left_cancel₀ hs (congrFun hh x)

end
end QuantumWalks.Transfer
