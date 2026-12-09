module

public import QuantumWalks.Network
public import Mathlib.Combinatorics.SimpleGraph.Diam

@[expose] public section

namespace QuantumWalks.Transfer
noncomputable section

structure Terminal (d i : ℕ) where
  vertex : Vertex d
  level : vertex.1.val = i
  unique_at : ∀ x : Vertex d, x.1.val=i → x=vertex

def terminal (d : ℕ) (hd : 2≤d) (i : Fin (d+1)) (h : i.val=0 ∨ i.val=d) : Terminal d i := by
  have hC : d.choose i=1 := by rcases h with H|H <;> simp [H]
  have hW : width d i=1 := by rcases h with H|H <;> simp [width,endLayer,H]
  have hL := (layer d i).small (show d.choose i ≤ d by omega)
  have hc : Fintype.card (Site d i)=1 := by
    rw [Fintype.card_prod,Fintype.card_fin,hW,mul_one]
    change Fintype.card (Fin _) = 1
    rw [Fintype.card_fin,hL,units_length,hC]
  let hx := Fintype.card_eq_one_iff.mp hc
  exact ⟨⟨i,hx.choose⟩,rfl,fun ⟨j,y⟩ he => by
    have hji : j=i := Fin.ext he
    subst j
    exact congrArg (Sigma.mk i) (hx.choose_spec y)⟩

def source (d : ℕ) (hd : 2≤d) : Terminal d 0 := terminal d hd 0 (Or.inl rfl)
def sink (d : ℕ) (hd : 2≤d) : Terminal d d := terminal d hd (Fin.last d) (Or.inr rfl)

theorem end_weight {d : ℕ} (hd : 2≤d) (x : Vertex d) (h : x.1.val=0 ∨ x.1.val=d) :
    weight d x.1 x.2 = scale d := by
  have hc : d.choose x.1=1 := by rcases h with h|h <;> simp [h]
  have hg := (small_tile (show d.choose x.1≤d by omega) x.2.1).1
  rcases h with h|h <;> simp [weight,factor,endLayer,root,hg,h]

theorem weight_pos (d i : ℕ) (x : Site d i) : 0 < weight d i x := by
  unfold weight factor root
  split <;> simp [scale]

private theorem edge_next {d : ℕ} (hd : 2≤d) (x : Vertex d) (hi : x.1.val<d) :
    ∃ y, y.1.val=x.1.val+1 ∧ (network d).Adj x y := by
  have hh := link_forward hd hi x.2
  have hpos : 0 < scale d*(d-x.1.val)*weight d x.1 x.2 := by
    have := weight_pos d x.1 x.2; have : 0<scale d := by unfold scale; positivity
    exact Nat.mul_pos (Nat.mul_pos this (by omega)) (weight_pos _ _ _)
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hh.trans_ne hpos.ne')
  let v : Vertex d := ⟨⟨x.1.val+1,by omega⟩,y⟩
  refine ⟨v,rfl, Or.inl ?_⟩
  rcases up_values x v with h|h
  · simp [up,v] at h; simp [h] at hy
  · exact h
where up_values {d : ℕ} (x y : Vertex d) : up x y=0 ∨ up x y=1 := by unfold up link wire arc; split_ifs <;> simp

private theorem edge_prev {d : ℕ} (hd : 2≤d) (x : Vertex d) (hi : 0<x.1.val) :
    ∃ y, y.1.val+1=x.1.val ∧ (network d).Adj x y := by
  obtain ⟨⟨i,hi'⟩,x⟩ := x
  cases i with
  | zero => exact (Nat.not_lt_zero 0 hi).elim
  | succ i =>
    have hh := link_backward hd (show i<d by omega) x
    have hs : 0 < scale d := by unfold scale; positivity
    have hp := Nat.mul_pos (Nat.mul_pos hs (Nat.succ_pos i)) (weight_pos d (i+1) x)
    obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hh.trans_ne hp.ne')
    refine ⟨⟨⟨i,by omega⟩,y⟩,rfl,Or.inr ?_⟩
    change (if i+1=i+1 then link d i (i+1) y x else 0)=1
    simp only [ite_true]
    unfold link wire arc at *
    split_ifs at * <;> simp_all

private theorem walk_to_end {d : ℕ} (hd : 2≤d) (dst : Terminal d 0) (x : Vertex d) :
    ∃ w : (network d).Walk x dst.vertex, w.length=x.1.val := by
  induction hn : x.1.val using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hz : n=0
    · have hx := dst.unique_at x (by omega); subst x; exact ⟨.nil,by simp [hz]⟩
    · obtain ⟨y,hy,he⟩ := edge_prev hd x (by omega)
      obtain ⟨w,hw⟩ := ih y.1.val (by omega) y rfl
      exact ⟨.cons he w,by simp [hw]; omega⟩

private theorem walk_to_last {d : ℕ} (hd : 2≤d) (dst : Terminal d d) (x : Vertex d) :
    ∃ w : (network d).Walk x dst.vertex, w.length=d-x.1.val := by
  induction hn : d-x.1.val using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have hbd := x.1.isLt
    by_cases hz : n=0
    · have hx := dst.unique_at x (by omega); subst x; exact ⟨.nil,by simp [hz]⟩
    · obtain ⟨y,hy,he⟩ := edge_next hd x (by omega)
      obtain ⟨w,hw⟩ := ih (d-y.1.val) (by omega) y rfl
      exact ⟨.cons he w,by simp [hw]; omega⟩

private theorem walk_lower {d : ℕ} {x y : Vertex d} (w : (network d).Walk x y) :
    y.1.val ≤ x.1.val+w.length := by
  induction w with
  | nil => simp
  | @cons x z y he w ih =>
    have hstep : z.1.val ≤ x.1.val+1 := by
      rcases he with h|h <;> unfold up at h <;> split_ifs at h <;> omega
    simp; omega

theorem terminal_distance {d : ℕ} (hd : 2≤d) :
    (network d).dist (source d hd).vertex (sink d hd).vertex=d := by
  obtain ⟨w,hw⟩ := walk_to_last hd (sink d hd) (source d hd).vertex
  obtain ⟨v,hv⟩ := (show (network d).Reachable _ _ from ⟨w⟩).exists_walk_length_eq_dist
  have h1 := SimpleGraph.dist_le w
  have h2 := walk_lower v
  have hs := (source d hd).level
  have ht := (sink d hd).level
  omega

theorem network_connected {d : ℕ} (hd : 2≤d) : (network d).Connected := by
  let : Nonempty (Vertex d) := ⟨(source d hd).vertex⟩
  constructor
  intro x y
  obtain ⟨wx,_⟩ := walk_to_end hd (source d hd) x
  obtain ⟨wy,_⟩ := walk_to_end hd (source d hd) y
  exact ⟨wx.append wy.reverse⟩

theorem diameter {d : ℕ} (hd : 2≤d) : (network d).diam=d := by
  let : Nonempty (Vertex d) := ⟨(source d hd).vertex⟩
  have hc := network_connected hd
  have hl := SimpleGraph.dist_le_diam ((SimpleGraph.connected_iff_ediam_ne_top).mp hc)
    (u := (source d hd).vertex) (v := (sink d hd).vertex)
  rw [terminal_distance hd] at hl
  obtain ⟨x,y,hxy⟩ := (network d).exists_dist_eq_diam
  obtain ⟨w1,h1⟩ := walk_to_end hd (source d hd) x
  obtain ⟨w2,h2⟩ := walk_to_end hd (source d hd) y
  obtain ⟨w3,h3⟩ := walk_to_last hd (sink d hd) x
  obtain ⟨w4,h4⟩ := walk_to_last hd (sink d hd) y
  have hp := SimpleGraph.dist_le (w1.append w2.reverse)
  have hq := SimpleGraph.dist_le (w3.append w4.reverse)
  simp [h1,h2,h3,h4] at hp hq
  have := x.1.isLt; have := y.1.isLt; omega

end
end QuantumWalks.Transfer
