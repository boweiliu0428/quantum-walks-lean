module

public import QuantumWalks.Characters
public import QuantumWalks.Projectors
public import QuantumWalks.Rank
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

@[expose] public section

namespace QuantumWalks.Mixing
noncomputable section
open Matrix

abbrev Vert (n : ℕ) := Bool × Frequency n
abbrev Mode (n : ℕ) := Frequency n × Bool
instance (n : ℕ) : Nonempty (Frequency n) := ⟨origin n⟩
instance adjacencyDecidable (n : ℕ) : DecidableRel (graph n).Adj :=
  fun x y => inferInstanceAs (Decidable (connection n (channel x.1 y.1) (plus n x.2 y.2)=1))

def adjacency (n : ℕ) := (graph n).adjMatrix ℝ

private theorem adjacency_entry (n : ℕ) (a b : Bool) (x z : Frequency n) :
    adjacency n (a,x) (b,z) = (connection n (channel a b) (plus n x z) : ℝ) := by
  change (if connection n (channel a b) (plus n x z)=1 then (1:ℝ) else 0) = _
  rcases connection_binary n (channel a b) (plus n x z) with h|h <;> simp [h]

def E (n : ℕ) (i : Mode n) : Matrix (Vert n) (Vert n) ℝ :=
  fun x v => (char n i.1 x.2 : ℝ) * char n i.1 v.2 *
    projector (block n i.1) i.2 x.1 v.1 / Fintype.card (Frequency n)

def lam (n : ℕ) (i : Mode n) := eigenvalue (block n i.1) i.2

private theorem eqSum {α : Type*} [Fintype α] (f g : α → ℝ) (k : ℝ) :
    (∑ z, f z * (g z * k)) = (∑ z, f z * g z)*k := by
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring

private theorem convR (n : ℕ) (a b : Bool) (x y : Frequency n) :
    (∑ z, adjacency n (a,x) (b,z) * (char n y z:ℝ)) =
      (char n y x:ℝ) * coeff (block n y) a b := by
  simp_rw [adjacency_entry]
  have hh := convolution n (channel a b) x y
  cases a <;> cases b <;> simp [coeff,coeff.channelEntry,Channel.entry,channel] at hh ⊢ <;> exact_mod_cast hh

theorem resolution_action (n : ℕ) (i : Mode n) :
    adjacency n * E n i = lam n i • E n i := by
  rcases i with ⟨y,e⟩
  ext ⟨a,x⟩ ⟨b,v⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.smul_apply,smul_eq_mul]
  let w := (char n y v : ℝ) / Fintype.card (Frequency n)
  have h (c : Bool) (z : Frequency n) : E n (y,e) (c,z) (b,v) =
        (char n y z:ℝ) * (projector (block n y) e c b * w) := by unfold E w; ring
  simp only [h,eqSum,convR]
  change _ = eigenvalue (block n y) e * ((char n y x:ℝ) * (projector (block n y) e a b * w))
  linear_combination (char n y x:ℝ) * w * projector_action (disc_pos n y) e a b

theorem resolution_one (n : ℕ) : ∑ i, E n i = (1 : Matrix (Vert n) (Vert n) ℝ) := by
  classical
  ext ⟨a,x⟩ ⟨b,z⟩
  simp only [Matrix.sum_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  have h (y : Frequency n) : E n (y,true) (a,x) (b,z) + E n (y,false) (a,x) (b,z) =
      ((char n y x * char n y z : ℤ):ℝ) * ((if a=b then 1 else 0)/Fintype.card (Frequency n)) := by
    unfold E; push_cast
    rw [← projector_sum (block n y)]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul, ← Int.cast_sum,orthogonal]
  by_cases he : a=b <;> by_cases hx : x=z <;> simp [he,hx,Matrix.one_apply]

def rho (n : ℕ) : ℝ := (∑ y, bias (block n y)) / Fintype.card (Frequency n)

theorem rho_pos (n : ℕ) : 0 < rho n := by
  unfold rho
  apply div_pos _ (by positivity)
  apply Finset.sum_pos (fun y _ => ?_) Finset.univ_nonempty
  obtain ⟨ha,hc,_⟩ := block_parity n y
  have h : (block n y).a ≠ (block n y).c := by omega
  have h' : ((block n y).a:ℝ) ≠ (block n y).c := by exact_mod_cast h
  apply div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))
  exact_mod_cast disc_pos n y

/-- Spectral average mixing, with one summand per distinct eigenvalue. -/
def mixing (n : ℕ) : Matrix (Vert n) (Vert n) ℝ :=
  fun u v => ∑ i, (E n i u v)^2

theorem mixing_entry (n : ℕ) (a b : Bool) (x z : Frequency n) :
    mixing n (a,x) (b,z) =
      (if a=b then 1+rho n else 1-rho n)/(2*Fintype.card (Frequency n)) := by
  let N : ℝ := Fintype.card (Frequency n)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have h (y : Frequency n) : E n (y,true) (a,x) (b,z)^2 + E n (y,false) (a,x) (b,z)^2 =
      (1+(if a=b then bias (block n y) else -bias (block n y)))/(2*N^2) := by
    have hx : (char n y x : ℝ)^2=1 := by exact_mod_cast char_sq n y x
    have hz : (char n y z : ℝ)^2=1 := by exact_mod_cast char_sq n y z
    unfold E; simp only [div_pow,mul_pow,hx,hz,one_mul]
    rw [← add_div,add_comm,projector_squares (disc_pos n y)]
    dsimp [N]; ring
  unfold mixing
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,h, ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one]
  by_cases hh : a=b <;> simp [hh,rho,N,Finset.sum_neg_distrib] <;> field_simp
  ring

theorem mixing_rank (n : ℕ) : (mixing n).rank = 2 := by
  let e : Vert n ≃ Fin 2 × Frequency n := finTwoEquiv.symm.prodCongr (Equiv.refl _)
  have hm : mixing n =
      (layerMatrix (V := Frequency n) (rho n) (2*Fintype.card (Frequency n))).submatrix e e := by
    ext ⟨a,x⟩ ⟨b,z⟩
    rw [mixing_entry]
    cases a <;> cases b <;> rfl
  rw [hm,Matrix.rank_submatrix]
  exact layerMatrix_rank _ _ (rho_pos n).ne' (by positivity)

theorem graph_order (n : ℕ) : Fintype.card (Vert n) = 4^(n+3) := by
  rw [Fintype.card_prod,frequency_card,Fintype.card_bool,pow_add]; ring

end
end QuantumWalks.Mixing
