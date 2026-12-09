module

public import QuantumWalks.Fibres

@[expose] public section

namespace QuantumWalks.Transfer
noncomputable section

abbrev Vertex (d : ℕ) := (i : Fin (d+1)) × Site d i.val

def up {d : ℕ} (x y : Vertex d) := if x.1.val+1=y.1.val then link d x.1 y.1 x.2 y.2 else 0

def network (d : ℕ) : SimpleGraph (Vertex d) where
  Adj x y := up x y=1 ∨ up y x=1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x => by simp [up]⟩

instance (d : ℕ) : DecidableRel (network d).Adj :=
  fun x y => inferInstanceAs (Decidable (up x y=1 ∨ up y x=1))

private theorem up_binary {d : ℕ} (x y : Vertex d) : up x y=0 ∨ up x y=1 := by
  unfold up link wire arc
  split_ifs <;> simp

theorem network_entry {d : ℕ} (x y : Vertex d) :
    (network d).adjMatrix ℂ x y = (up x y:ℂ) + up y x := by
  change (if up x y=1 ∨ up y x=1 then _ else _) = _
  have hex : ¬(up x y=1 ∧ up y x=1) := by
    rintro ⟨h1,h2⟩
    unfold up at h1 h2
    split_ifs at h1 h2; omega
  rcases up_binary x y with hx|hx <;> rcases up_binary y x with hy|hy <;> simp_all

private theorem sum_next {d : ℕ} (hd : 2≤d) (x : Vertex d) (F : ℕ → ℂ) :
    ∑ y : Vertex d, (up x y:ℂ) * (weight d y.1 y.2 * F y.1) =
      (scale d*(d-x.1.val)*weight d x.1 x.2 : ℕ) * F (x.1.val+1) := by
  rw [Fintype.sum_sigma]
  have H (j : Fin (d+1)) :
      (∑ y : Site d j.val, (up x ⟨j,y⟩:ℂ)*(weight d j y * F j)) =
        if x.1.val+1=j.val then (scale d*(d-x.1.val)*weight d x.1 x.2:ℕ)*F (x.1.val+1) else 0 := by
    rcases j with ⟨j,hj⟩
    by_cases h : x.1.val+1=j
    · subst j
      simp only [up,ite_true]
      rw [show (∑ y, (link d x.1 (x.1.val+1) x.2 y:ℂ) * (weight d (x.1.val+1) y * F (x.1.val+1))) =
        (∑ y, ((link d x.1 (x.1.val+1) x.2 y * weight d (x.1.val+1) y : ℕ):ℂ))*F (x.1.val+1) by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; push_cast; ring]
      rw [← Nat.cast_sum,link_forward hd (by omega)]
    · simp [up,h]
  simp_rw [H]
  rw [Fin.sum_univ_eq_sum_range (fun j => if x.1.val+1=j then _ else _)]
  by_cases h : x.1.val<d
  · simp [Finset.sum_ite_eq,Finset.mem_range,show x.1.val+1<d+1 by omega]
  · have hh : d-x.1.val=0 := by omega
    simp [hh]

private theorem sum_prev {d : ℕ} (hd : 2≤d) (x : Vertex d) (F : ℕ → ℂ) :
    ∑ y : Vertex d, (up y x:ℂ) * (weight d y.1 y.2 * F y.1) =
      (scale d*x.1.val*weight d x.1 x.2 : ℕ) * F (x.1.val-1) := by
  rw [Fintype.sum_sigma]
  obtain ⟨⟨i,hi⟩,x⟩ := x
  cases i with
  | zero => simp [up]
  | succ i =>
    have H (j : Fin (d+1)) :
        (∑ y : Site d j.val, (up ⟨j,y⟩ (⟨⟨i+1,hi⟩,x⟩ : Vertex d):ℂ)*(weight d j y*F j)) =
          if i=j.val then (scale d*(i+1)*weight d (i+1) x:ℕ)*F i else 0 := by
      rcases j with ⟨j,hj⟩
      by_cases h : i=j
      · subst j
        simp only [up,ite_true]
        rw [show (∑ y, (link d i (i+1) y x:ℂ) * (weight d i y * F i)) =
          (∑ y, ((link d i (i+1) y x * weight d i y:ℕ):ℂ))*F i by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; push_cast; ring]
        rw [← Nat.cast_sum,link_backward hd (by omega)]
      · simp [up,h,Ne.symm h]
    simp_rw [H]
    rw [Fin.sum_univ_eq_sum_range (fun j => if i=j then _ else _)]
    simp [Finset.sum_ite_eq,Finset.mem_range,show i<d+1 by omega]

/-- Exact adjacency action on profiles constant up to the specified vertex weight. -/
theorem adjacency_profile {d : ℕ} (hd : 2≤d) (x : Vertex d) (F : ℕ → ℂ) :
    ((network d).adjMatrix ℂ).mulVec (fun y => (weight d y.1 y.2:ℂ)*F y.1) x =
    (scale d:ℂ)*weight d x.1 x.2*
      (((d-x.1.val:ℕ):ℂ)*F (x.1.val+1) + (x.1.val:ℂ)*F (x.1.val-1)) := by
  simp only [Matrix.mulVec, dotProduct,network_entry,add_mul,Finset.sum_add_distrib]
  rw [sum_next hd,sum_prev hd]; push_cast; ring

theorem vertex_bound (d : ℕ) (hd : 0<d) : Fintype.card (Vertex d) ≤
    (d+1)*(4*(d+1))*(10*d)^2 := by
  rw [Fintype.card_sigma]
  have hw (i : Fin (d+1)) : width d i ≤ (10*d)^2 := by
    unfold width
    split
    · exact Nat.one_le_pow _ _ (by omega)
    · exact Nat.pow_le_pow_left (scale_bounds hd).2.le _
  calc
    _ ≤ ∑ _i : Fin (d+1), (4*(d+1))*(10*d)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_prod,Fintype.card_fin]
      change Fintype.card (Fin _) * _ ≤ _
      rw [Fintype.card_fin]
      exact Nat.mul_le_mul (layer d i).count (hw i)
    _ = _ := by simp; ring

end
end QuantumWalks.Transfer
