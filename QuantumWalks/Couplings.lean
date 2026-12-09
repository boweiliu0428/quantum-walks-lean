module

public import QuantumWalks.Tiles
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace QuantumWalks.Transfer

def overlap (i j k l : ℕ) := min j l - max i k

theorem overlap_symm (i j k l : ℕ) : overlap i j k l = overlap k l i j := by
  simp [overlap,min_comm,max_comm]

private theorem overlap_add {i j k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    overlap i j k l + overlap i j l m = overlap i j k m := by unfold overlap; omega

theorem Partition.ordered {a b : ℕ} {ts : List Tile} (h : Partition a b ts) : a ≤ b := by
  induction h with
  | nil => rfl
  | @cons t _ _ _ ih => exact (Nat.le_add_right t.start t.mass).trans ih

theorem Partition.overlaps {a b : ℕ} {ts : List Tile} (h : Partition a b ts)
    (i j scale : ℕ) :
    (ts.map (fun t => overlap i j (scale*t.start) (scale*t.stop))).sum =
       overlap i j (scale*a) (scale*b) := by
  induction h with
  | nil => simp [overlap]
  | @cons t _ _ h ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    apply overlap_add
    · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · exact Nat.mul_le_mul_left _ h.ordered

theorem Partition.row_mass {C : ℕ} {ts : List Tile} (h : Partition 0 C ts)
    {i j b : ℕ} (hj : j ≤ b*C) :
    (ts.map (fun t => overlap i j (b*t.start) (b*t.stop))).sum = j-i := by
  rw [h.overlaps]; simp [overlap, Nat.min_eq_left hj]

theorem Partition.tile_bounds {a b : ℕ} {ts : List Tile} (h : Partition a b ts)
    {t : Tile} (ht : t ∈ ts) : a ≤ t.start ∧ t.stop ≤ b := by
  induction h with
  | nil => simp at ht
  | @cons s c ss hh ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨le_rfl,hh.ordered⟩
    · obtain ⟨h1,h2⟩ := ih ht
      exact ⟨(Nat.le_add_right _ _).trans h1,h2⟩

private theorem overlap_dvd {v i j k l : ℕ} (hi : v ∣ i) (hj : v ∣ j)
    (hk : v ∣ k) (hl : v ∣ l) : v ∣ overlap i j k l := by
  unfold overlap
  apply Nat.dvd_sub
  · rcases le_total j l with h|h
    · simpa [min_eq_left h] using hj
    · simpa [min_eq_right h] using hl
  · rcases le_total i k with h|h
    · simpa [max_eq_right h] using hk
    · simpa [max_eq_left h] using hi

def root (t : Tile) := 2^t.level

theorem mass_sq (t : Tile) : t.mass = (root t)^2 := by
  unfold Tile.mass root
  rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

/-- An overlap has enough dyadic divisibility to realize its rescaled
coupling by an integral degree between two cells. -/
theorem scaled_degree {t u : Tile} {a b k : ℕ}
    (ht : t.mass ∣ t.start) (hu : u.mass ∣ u.start)
    (hk : max t.level u.level - min t.level u.level ≤ k) :
    root t * root u ∣ 2^k * overlap (a*t.start) (a*t.stop) (b*u.start) (b*u.stop) := by
  let m := min t.level u.level
  have hmt : 4^m ∣ t.mass := Nat.pow_dvd_pow _ (min_le_left _ _)
  have hmu : 4^m ∣ u.mass := Nat.pow_dvd_pow _ (min_le_right _ _)
  have hd : 4^m ∣ overlap (a*t.start) (a*t.stop) (b*u.start) (b*u.stop) := by
    apply overlap_dvd
    · exact dvd_mul_of_dvd_right (hmt.trans ht) _
    · exact dvd_mul_of_dvd_right (dvd_add (hmt.trans ht) hmt) _
    · exact dvd_mul_of_dvd_right (hmu.trans hu) _
    · exact dvd_mul_of_dvd_right (dvd_add (hmu.trans hu) hmu) _
  apply dvd_trans _ (Nat.mul_dvd_mul_left (2^k) hd)
  unfold root
  rw [← pow_add, show (4:ℕ)^m = 2^(m+m) by rw [← two_mul, pow_mul]; rfl, ← pow_add]
  exact Nat.pow_dvd_pow _ (by dsimp [m]; omega)

theorem coupling_cap {a b d h w z : ℕ} (ha : a ≤ d) (hb : b ≤ d)
    (hl : h ≤ a*w^2) (hr : h ≤ b*z^2) : h ≤ d*w*z := by
  rcases le_total w z with hw|hz
  · calc
      h ≤ d*w^2 := hl.trans (Nat.mul_le_mul_right _ ha)
      _ ≤ d*w*z := by rw [sq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hw
  · calc
      h ≤ d*z^2 := hr.trans (Nat.mul_le_mul_right _ hb)
      _ ≤ d*w*z := by nlinarith [Nat.mul_le_mul_left (d*z) hz]

end QuantumWalks.Transfer
