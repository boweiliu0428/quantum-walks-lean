module

public import QuantumWalks.Mixing
public import QuantumWalks.Evolution
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace QuantumWalks.Mixing
noncomputable section
open Matrix Filter MeasureTheory Complex
open scoped Topology ComplexConjugate

private theorem exp_on_factor {V : Type} [Fintype V] [DecidableEq V]
    (A P : Matrix V V ℂ) (z r : ℂ) (h : A*P=r • P) :
    NormedSpace.exp (z • A) * P = Complex.exp (z*r) • P := by
  let D : Matrix V V ℂ := diagonal (fun _ => r)
  have hD : D = r • 1 := by ext x y; by_cases h:x=y <;> simp [D,h]
  have hh : A*P=P*D := by rw [hD,Matrix.mul_smul,Matrix.mul_one,h]
  rw [Transfer.intertwine_exp A P D hh z]
  have hz : z • D = diagonal (fun _ => z*r) := by rw [← Matrix.diagonal_smul]; rfl
  rw [hz,Matrix.exp_diagonal]
  ext x y
  simp [Matrix.mul_diagonal,← Complex.exp_eq_exp_ℂ,mul_comm]

def walk (n : ℕ) (t : ℝ) : Matrix (Vert n) (Vert n) ℂ :=
  NormedSpace.exp ((-(t:ℂ)*I) • (graph n).adjMatrix ℂ)

private theorem walk_expansion (n : ℕ) (t : ℝ) (x v : Vert n) :
    walk n t x v = ∑ i, Complex.exp ((-(t:ℂ)*I)*(lam n i:ℂ)) * (E n i x v:ℂ) := by
  let A := (graph n).adjMatrix ℂ
  let P (i : Mode n) : Matrix (Vert n) (Vert n) ℂ := (E n i).map Complex.ofReal
  have hA (a b : Vert n) : A a b = (adjacency n a b:ℂ) := by
    simp [A,adjacency,SimpleGraph.adjMatrix_apply]; split <;> rfl
  have hp (i) : A*P i = (lam n i:ℂ) • P i := by
    ext a b
    have hh := congrArg (fun M : Matrix (Vert n) (Vert n) ℝ => (M a b:ℂ)) (resolution_action n i)
    simpa [Matrix.mul_apply,hA,P] using hh
  have hsum : ∑ i, P i = 1 := by
    let inc : Matrix (Vert n) (Vert n) ℝ →+* Matrix (Vert n) (Vert n) ℂ := Complex.ofRealHom.mapMatrix
    change ∑ i, inc (E n i) = 1
    rw [← map_sum, resolution_one, map_one]
  have H : walk n t = ∑ i, Complex.exp ((-(t:ℂ)*I)*(lam n i:ℂ)) • P i := by
    calc
      walk n t = walk n t * ∑ i, P i := by rw [hsum,Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun i _ => exp_on_factor _ _ _ _ (hp i)
  simpa [P] using congrArg (fun M : Matrix (Vert n) (Vert n) ℂ => M x v) H

private def oscillation (w t : ℝ) := Complex.exp (((w:ℂ)*I)*t)

private theorem oscillation_cont (w : ℝ) : Continuous (oscillation w) := by unfold oscillation; fun_prop

private theorem osc_avg (w : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in 0..T, oscillation w t)/(T:ℂ))
      atTop (𝓝 (if w=0 then (1:ℂ) else 0)) := by
  by_cases hw : w=0
  · subst w
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    simp [oscillation,Complex.ofReal_ne_zero.mpr hT.ne']
  · simp only [hw,ite_false]
    have hc : (w:ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) I_ne_zero
    apply squeeze_zero_norm' (a := fun T : ℝ => (2/‖(w:ℂ)*I‖)/T)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      unfold oscillation
      rw [integral_exp_mul_complex hc]
      simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
      gcongr
      have hh := norm_sub_le (Complex.exp ((w:ℂ)*I*T)) (1:ℂ)
      norm_num [Complex.norm_exp] at hh
      exact hh
    · exact tendsto_const_nhds.div_atTop tendsto_id

private theorem prob_expansion {ι : Type} [Fintype ι] (l p : ι → ℝ) (t : ℝ) :
    ((Complex.normSq (∑ i, Complex.exp ((-(t:ℂ)*I)*(l i:ℂ)) * (p i:ℂ)):ℝ):ℂ) =
      ∑ i, ∑ j, ((p i:ℂ)*p j)*oscillation (l i-l j) t := by
  rw [← Complex.mul_conj]
  simp only [map_sum,map_mul,← Complex.exp_conj,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold oscillation
  simp only [map_neg,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  rw [show (((l i:ℂ)-l j)*I)*(t:ℂ) = (-(t:ℂ)*I)*(l j:ℂ) + (-(t:ℂ)*(-I))*(l i:ℂ) by ring,
    Complex.exp_add]
  ring

/-- Entrywise Cesàro limit of the probabilities of the actual adjacency exponential. -/
theorem average_limit (n : ℕ) (x v : Vert n) :
    Tendsto (fun T : ℝ => (∫ t in 0..T, ((Complex.normSq (walk n t x v):ℝ):ℂ))/(T:ℂ))
      atTop (𝓝 (mixing n x v:ℂ)) := by
  classical
  let p (i : Mode n) := E n i x v
  let f (i j : Mode n) (t : ℝ) := ((p i:ℂ)*p j)*oscillation (lam n i-lam n j) t
  have hc i j : Continuous (f i j) := continuous_const.mul (oscillation_cont _)
  have hfun (T : ℝ) : (∫ t in 0..T, ((Complex.normSq (walk n t x v):ℝ):ℂ))/(T:ℂ) =
      ∑ i, ∑ j, ((p i:ℂ)*p j)*((∫ t in 0..T, oscillation (lam n i-lam n j) t)/(T:ℂ)) := by
    simp_rw [walk_expansion,prob_expansion]
    change (∫ t in 0..T, ∑ i, ∑ j, f i j t)/(T:ℂ) = _
    rw [intervalIntegral.integral_finsetSum (fun i _ => (continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _ => (hc _ j).intervalIntegrable _ _)]
    simp only [f,intervalIntegral.integral_const_mul,Finset.sum_div,mul_div_assoc]
  simp_rw [hfun]
  have lim := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
    (fun j _ => (osc_avg (lam n i-lam n j)).const_mul ((p i:ℂ)*p j)))
  have hinj : Function.Injective (lam n) := eigenvalue_injective n
  convert lim using 2
  simp [sub_eq_zero,hinj.eq_iff,mul_ite,mixing,p,sq]

end
end QuantumWalks.Mixing
