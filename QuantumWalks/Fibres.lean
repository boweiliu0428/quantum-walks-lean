module

public import QuantumWalks.Degrees
public import Mathlib.Algebra.Group.Translate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

@[expose] public section

namespace QuantumWalks.Transfer
noncomputable section

def endLayer (d i : ℕ) : Bool := i==0 || i==d
def width (d i : ℕ) := if endLayer d i then 1 else (scale d)^2
def factor (d i : ℕ) := if endLayer d i then scale d else 1

def arc (k r x y : ℕ) : ℕ := if ((k-x)+y)%k < r then 1 else 0

private theorem cut_count {k r : ℕ} (h : r ≤ k) :
    ∑ x : Fin k, (if x.val<r then 1 else 0 : ℕ) = r := by
  rcases lt_or_eq_of_le h with hr|rfl
  · let t : Fin k := ⟨r,hr⟩
    change (∑ x : Fin k, if x<t then 1 else 0) = t.val
    simp [Finset.filter_gt_eq_Iio]
  · simp

theorem arc_row {k r : ℕ} (hr : r ≤ k) (x : Fin k) :
    ∑ y : Fin k, arc k r x.val y.val = r := by
  let : NeZero k := ⟨Nat.ne_of_gt x.pos⟩
  exact (Fintype.sum_equiv (Equiv.subRight x) _ (fun y : Fin k => if y.val<r then 1 else 0) (fun _ => rfl)).trans (cut_count hr)

theorem arc_col {k r : ℕ} (hr : r ≤ k) (y : Fin k) :
    ∑ x : Fin k, arc k r x.val y.val = r := by
  let : NeZero k := ⟨Nat.ne_of_gt y.pos⟩
  exact (Fintype.sum_equiv (Equiv.subLeft y) _ (fun x : Fin k => if x.val<r then 1 else 0) (fun _ => rfl)).trans (cut_count hr)

def wire (d i j r x y : ℕ) : ℕ :=
  if endLayer d i || endLayer d j then 1 else arc ((scale d)^2) r x y

private theorem wire_row {d i j r : ℕ} (_hd : 0<d)
    (hi : ¬(endLayer d i=true ∧ endLayer d j=true))
    (hr : (endLayer d i || endLayer d j) = true → r=scale d)
    (hc : r ≤ (scale d)^2) (x : Fin (width d i)) :
    (∑ y : Fin (width d j), wire d i j r x.val y.val)*factor d j = factor d i*r := by
  rw [Fin.sum_univ_eq_sum_range (fun y => wire d i j r x.val y)]
  cases h : endLayer d i <;> cases h' : endLayer d j
  · simp only [wire,h,h',width,factor,Bool.false_or,Bool.false_eq_true,ite_false,one_mul,mul_one]
    rw [← Fin.sum_univ_eq_sum_range]
    apply arc_row hc ⟨x.val,by simpa [width,h] using x.isLt⟩
  · simp [wire,h,h',width,factor,hr (by simp [h,h'])]
  · simp [wire,h,h',width,factor,hr (by simp [h,h']),sq]
  · exact (hi ⟨h,h'⟩).elim

private theorem wire_col {d i j r : ℕ} (_hd : 0<d)
    (hi : ¬(endLayer d i=true ∧ endLayer d j=true))
    (hr : (endLayer d i || endLayer d j) = true → r=scale d)
    (hc : r ≤ (scale d)^2) (y : Fin (width d j)) :
    (∑ x : Fin (width d i), wire d i j r x.val y.val)*factor d i = factor d j*r := by
  rw [Fin.sum_univ_eq_sum_range (fun x => wire d i j r x y.val)]
  cases h : endLayer d i <;> cases h' : endLayer d j
  · simp only [wire,h,h',width,factor,Bool.false_or,Bool.false_eq_true,ite_false,one_mul,mul_one]
    rw [← Fin.sum_univ_eq_sum_range]
    apply arc_col hc ⟨y.val,by simpa [width,h'] using y.isLt⟩
  · simp [wire,h,h',width,factor,hr (by simp [h,h']),sq]
  · simp [wire,h,h',width,factor,hr (by simp [h,h'])]
  · exact (hi ⟨h,h'⟩).elim

theorem small_tile {d i : ℕ} (h : d.choose i ≤ d) (u : cells d i) :
    (tile d i u).level=0 ∧ (tile d i u).start < d.choose i := by
  have H := tile_mem u
  rw [(layer d i).small h] at H
  have hh := units_mem H
  simpa using And.intro hh.1 hh.2.2

def rate (d i j : ℕ) (u : cells d i) (v : cells d j) :=
  degree d (d-i) (i+1) (tile d i u) (tile d j v)

private theorem unit_shared {d : ℕ} {t u : Tile} (ht : t.level=0) (hu : u.level=0)
    (hx : t.start=0) (hy : u.start<d) :
    degree d d 1 t u = scale d := by
  unfold degree shared overlap root Tile.stop Tile.mass
  simp [ht,hu,hx,Nat.min_eq_right (show u.start+1 ≤ d by omega)]

theorem end_rate {d i : ℕ} (hd : 2 ≤ d) (hi : i<d)
    (u : cells d i) (v : cells d (i+1)) (h : (endLayer d i || endLayer d (i+1))=true) :
    rate d i (i+1) u v = scale d := by
  simp [endLayer] at h
  rcases (show i=0 ∨ i+1=d by omega) with rfl|he
  · have h1 := small_tile (i := 0) (by simpa using (show 1≤d by omega)) u
    have h2 := small_tile (i := 1) (by simp) v
    simp only [Nat.choose_zero_right,Nat.choose_one_right] at h1 h2
    exact unit_shared h1.1 h2.1 (by omega) h2.2
  · have h1 : d.choose i=d := by rw [← he]; simp
    have h2 : d.choose (i+1)=1 := by rw [he,Nat.choose_self]
    have hu := small_tile h1.le u
    have hv := small_tile (show d.choose (i+1) ≤ d by omega) v
    unfold rate
    rw [degree_symm, show d-i=1 by omega]
    rw [show degree d (i+1) 1 = degree d d 1 by rw [he]]
    exact unit_shared hv.1 hu.1 (by omega) (by omega)

abbrev Site (d i : ℕ) := cells d i × Fin (width d i)
def weight (d i : ℕ) (x : Site d i) := factor d i * root (tile d i x.1)
def link (d i j : ℕ) (x : Site d i) (y : Site d j) :=
  wire d i j (rate d i j x.1 y.1) x.2.val y.2.val

theorem link_forward {d i : ℕ} (hd : 2 ≤ d) (hi : i<d) (x : Site d i) :
    ∑ y : Site d (i+1), link d i (i+1) x y * weight d (i+1) y =
    scale d*(d-i)*weight d i x := by
  have hends : ¬(endLayer d i=true ∧ endLayer d (i+1)=true) := by simp [endLayer]; omega
  rw [Fintype.sum_prod_type]
  simp only [link,weight]
  have H (v : cells d (i+1)) := wire_row (by omega : 0<d) hends
    (end_rate hd hi x.1 v) (degree_cap _ _ (by omega) (by omega) (by omega)) x.2
  simp_rw [← Nat.mul_assoc,← Finset.sum_mul,H,Nat.mul_assoc,← Finset.mul_sum]
  unfold rate
  rw [layer_balance d i hi]
  ring

theorem link_backward {d i : ℕ} (hd : 2 ≤ d) (hi : i<d) (y : Site d (i+1)) :
    ∑ x : Site d i, link d i (i+1) x y * weight d i x =
    scale d*(i+1)*weight d (i+1) y := by
  have hends : ¬(endLayer d i=true ∧ endLayer d (i+1)=true) := by simp [endLayer]; omega
  rw [Fintype.sum_prod_type]
  simp only [link,weight]
  have H (u : cells d i) := wire_col (by omega : 0<d) hends
    (end_rate hd hi u y.1) (degree_cap _ _ (by omega) (by omega) (by omega)) y.2
  simp_rw [← Nat.mul_assoc,← Finset.sum_mul,H,Nat.mul_assoc,← Finset.mul_sum]
  unfold rate
  rw [layer_balance_back d i hi]
  ring

end
end QuantumWalks.Transfer
