module

public import QuantumWalks.Couplings
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace QuantumWalks.Transfer

structure Layer (d C : ℕ) where
  tiles : List Tile
  part : Partition 0 C tiles
  count : tiles.length ≤ 4*(d+1)
  aligned : ∀ t ∈ tiles, t.mass ∣ t.start
  controlled : ∀ t ∈ tiles, Good C t ∨ (t.level=0 ∧ C ≤ d)
  small : C ≤ d → tiles = units 0 C

def layer (d i : ℕ) : Layer d (d.choose i) := by
  let C := d.choose i
  change Layer d C
  by_cases h : C ≤ d
  · refine ⟨units 0 C,(by simpa using units_partition 0 C),?_,?_,?_,fun _ => rfl⟩
    · rw [units_length]; omega
    · intro t ht; simp [Tile.mass,(units_mem ht).1]
    · intro t ht; exact Or.inr ⟨(units_mem ht).1,h⟩
  · have hC : C < 4^(d+1) := by
      have h' := Nat.choose_le_two_pow d i
      have hh := Nat.pow_le_pow_left (by decide : 2≤4) d
      change d.choose i < _
      rw [pow_succ]; have := Nat.two_pow_pos d; omega
    have H := tiling_spec (d+1) C hC
    exact ⟨ordinary (d+1) C,H.1,H.2.1,
      fun t ht => (H.2.2 t ht).1,
      fun t ht => Or.inl (H.2.2 t ht),fun hh => (h hh).elim⟩

def scale (d : ℕ) := 2^(Nat.clog 2 (5*d))

theorem scale_bounds {d : ℕ} (hd : 0<d) : 5*d ≤ scale d ∧ scale d < 10*d := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have hx : 1 < 5*d := by omega
  have h := Nat.pow_pred_clog_lt_self 2 hx
  change 2^(Nat.clog 2 (5*d)-1) < 5*d at h
  have hp := Nat.clog_pos (by decide : 1<2) hx
  unfold scale
  nth_rw 1 [show Nat.clog 2 (5*d) = (Nat.clog 2 (5*d)-1)+1 by omega]
  rw [pow_succ]; omega

def shared (a b : ℕ) (t u : Tile) := overlap (a*t.start) (a*t.stop) (b*u.start) (b*u.stop)

theorem mass_bound {C D d a b : ℕ} (L : Layer d C) (R : Layer d D)
    {t u : Tile} (ht : t ∈ L.tiles) (hu : u ∈ R.tiles)
    (ha : 0<a) (hb : 0<b) (had : a ≤ d) (hbd : b ≤ d)
    (hab : a*C=b*D) (hpos : 0 < shared a b t u) :
    t.mass ≤ (5*d)^2 * u.mass := by
  have hmu : 0 < u.mass := by unfold Tile.mass; positivity
  have hmt := L.part.tile_bounds ht
  have hb' : b ≤ a*d := by nlinarith
  rcases L.controlled t ht with h|⟨h,_⟩
  · rcases R.controlled u hu with h'|⟨_,hD⟩
    · have hx : b*u.start ≤ a*t.stop := by unfold shared overlap at hpos; omega
      have hr := overlap_ratio h h' hab ha hb' le_rfl hx
      have hc : 16*d+1 ≤ (5*d)^2 := by nlinarith [show 1 ≤ d by omega, Nat.one_le_pow 2 d (by omega)]
      exact hr.trans (Nat.mul_le_mul_right _ hc)
    · have h1 : t.mass ≤ C := by unfold Tile.stop at hmt; omega
      have h2 : C ≤ b*D := by nlinarith
      have h3 := Nat.mul_le_mul hbd hD
      nlinarith [Nat.mul_le_mul_left ((5*d)^2) (show 1 ≤ u.mass by omega)]
  · simp only [Tile.mass,h,pow_zero]
    nlinarith [Nat.mul_le_mul_left ((5*d)^2) (show 1 ≤ 4^u.level by exact hmu)]

private theorem level_gap {t u : Tile} {d : ℕ} (hle : u.level ≤ t.level)
    (h : t.mass ≤ (5*d)^2*u.mass) : t.level-u.level ≤ Nat.clog 2 (5*d) := by
  have ht : t.level = (t.level-u.level)+u.level := by omega
  have hu : 0 < (4:ℕ)^u.level := by positivity
  unfold Tile.mass at h
  nth_rw 1 [ht] at h
  rw [pow_add] at h
  have hv := Nat.le_of_mul_le_mul_right h hu
  have hs : (4:ℕ)^(t.level-u.level) = ((2:ℕ)^(t.level-u.level))^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl
  rw [hs] at hv
  have hp : (2:ℕ)^(t.level-u.level) ≤ 5*d := by nlinarith
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (hp.trans (Nat.le_pow_clog (by decide) _))

/-- Every interface of two admissible layers admits integral degrees at
one common scale determined solely by the transfer distance. -/
theorem interface_integral {C D d a b : ℕ} (L : Layer d C) (R : Layer d D)
    {t u : Tile} (ht : t ∈ L.tiles) (hu : u ∈ R.tiles)
    (ha : 0<a) (hb : 0<b) (had : a ≤ d) (hbd : b ≤ d) (hab : a*C=b*D) :
    root t*root u ∣ scale d * shared a b t u := by
  by_cases h : shared a b t u = 0
  · simp [h]
  apply scaled_degree (L.aligned t ht) (R.aligned u hu)
  rcases le_total t.level u.level with H|H
  · rw [max_eq_right H,min_eq_left H]
    have h' : 0 < shared b a u t := by rw [shared,overlap_symm]; exact Nat.pos_of_ne_zero h
    exact level_gap H (mass_bound R L hu ht hb ha hbd had hab.symm h')
  · rw [max_eq_left H,min_eq_right H]
    exact level_gap H (mass_bound L R ht hu ha hb had hbd hab (Nat.pos_of_ne_zero h))

end QuantumWalks.Transfer
