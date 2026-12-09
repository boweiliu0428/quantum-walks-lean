module

public import QuantumWalks.Distance
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section

namespace QuantumWalks.Transfer
noncomputable section

theorem bipartite (d : ℕ) : (network d).IsBipartite := by
  refine ⟨⟨fun x => ⟨x.1.val%2,by omega⟩,?_⟩⟩
  intro x y h
  change _ ≠ _
  intro H
  have he := congrArg Fin.val H
  change x.1.val%2=y.1.val%2 at he
  rcases h with h|h <;> unfold up at h <;> split_ifs at h <;> omega

/-- A positive adjacency eigenvector of eigenvalue L bounds the mean degree by L. -/
private theorem degree_sum_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ x, 0<w x)
    (L : ℝ) (he : ∀ x, ∑ y ∈ G.neighborFinset x, w y = L*w x) :
    (∑ x, (G.degree x:ℝ)) ≤ Fintype.card V * L := by
  let f (x y : V) : ℝ := if G.Adj x y then w y/w x else 0
  have hs (x : V) : ∑ y, f x y = L := by
    simp only [f,← Finset.sum_filter,← G.neighborFinset_eq_filter,← Finset.sum_div,he]
    exact mul_div_cancel_right₀ L (hw x).ne'
  have hb (x y : V) : (if G.Adj x y then (1:ℝ) else 0) ≤ (f x y+f y x)/2 := by
    by_cases h : G.Adj x y
    · simp only [h,h.symm,f,ite_true]
      field_simp [hw x,hw y]
      nlinarith [sq_nonneg (w x-w y)]
    · simp [f,h,show ¬G.Adj y x from fun hh => h hh.symm]
  calc
    _ = ∑ x, ∑ y, (if G.Adj x y then (1:ℝ) else 0) :=
      Finset.sum_congr rfl fun x _ => G.degree_eq_sum_if_adj x
    _ ≤ ∑ x, ∑ y, (f x y+f y x)/2 :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hb x y
    _ = _ := by
      simp_rw [← Finset.sum_div,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun x y => f y x)]
      simp [hs]

theorem edge_bound {d : ℕ} (hd : 2≤d) :
    2 * (network d).edgeFinset.card ≤ Fintype.card (Vertex d) * (scale d*d) := by
  classical
  let G := network d
  let w (x : Vertex d) : ℝ := weight d x.1 x.2
  have he (x : Vertex d) : ∑ y ∈ G.neighborFinset x, w y = (scale d*d:ℕ)*w x := by
    have H := adjacency_profile hd x (fun _ => 1)
    rw [SimpleGraph.adjMatrix_mulVec_apply] at H
    have hh : d-x.1.val+x.1.val=d := Nat.sub_add_cancel (by have := x.1.isLt; omega)
    have h' : ((d-x.1.val:ℕ):ℂ)+(x.1.val:ℂ) = (d:ℂ) := by exact_mod_cast hh
    simp only [mul_one,h'] at H
    have H' : (∑ y ∈ G.neighborFinset x, (weight d y.1 y.2:ℂ)) =
      (scale d*d:ℕ)*(weight d x.1 x.2:ℂ) := by push_cast; rw [H]; ring
    dsimp [w]; exact_mod_cast H'
  have H := degree_sum_bound G w (fun x => by dsimp [w]; exact_mod_cast weight_pos d x.1 x.2)
    ((scale d*d:ℕ):ℝ) he
  have hn : (∑ x, G.degree x) ≤ Fintype.card (Vertex d)*(scale d*d) := by exact_mod_cast H
  simpa [G.sum_degrees_eq_twice_card_edges] using hn

end
end QuantumWalks.Transfer
