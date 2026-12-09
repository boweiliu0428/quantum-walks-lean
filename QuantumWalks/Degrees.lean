module

public import QuantumWalks.Layers

@[expose] public section

namespace QuantumWalks.Transfer

def degree (d a b : ℕ) (t u : Tile) := scale d * shared a b t u / (root t*root u)

theorem degree_symm (d a b : ℕ) (t u : Tile) : degree d a b t u = degree d b a u t := by
  unfold degree shared
  rw [overlap_symm,Nat.mul_comm (root t)]

theorem degree_balance {C D d a b : ℕ} (L : Layer d C) (R : Layer d D)
    {t u : Tile} (ht : t ∈ L.tiles) (hu : u ∈ R.tiles)
    (ha : 0<a) (hb : 0<b) (had : a ≤ d) (hbd : b ≤ d) (hab : a*C=b*D) :
    degree d a b t u * (root t*root u) = scale d * shared a b t u :=
  Nat.div_mul_cancel (interface_integral L R ht hu ha hb had hbd hab)

theorem degree_cap {d a b : ℕ} (t u : Tile) (hd : 0<d) (ha : a ≤ d) (hb : b ≤ d) :
    degree d a b t u ≤ (scale d)^2 := by
  have h1 : shared a b t u ≤ a*t.mass := by
    unfold shared overlap Tile.stop; simp only [Nat.mul_add]; omega
  have h2 : shared a b t u ≤ b*u.mass := by
    unfold shared overlap Tile.stop; simp only [Nat.mul_add]; omega
  rw [mass_sq] at h1 h2
  have hh := coupling_cap ha hb h1 h2
  have hs := (scale_bounds hd).1
  unfold degree
  apply Nat.div_le_of_le_mul
  calc
    scale d * shared a b t u ≤ scale d * (d*root t*root u) := Nat.mul_le_mul_left _ hh
    _ ≤ scale d * (scale d*root t*root u) := by gcongr; omega
    _ = _ := by ring

private theorem list_sum_mul {α : Type} (l : List α) (f : α → ℕ) (k : ℕ) :
    (l.map f).sum * k = (l.map (fun x => f x * k)).sum := by
  induction l <;> simp [*,Nat.add_mul]

theorem row_balance {C D d a b : ℕ} (L : Layer d C) (R : Layer d D)
    {t : Tile} (ht : t ∈ L.tiles) (ha : 0<a) (hb : 0<b)
    (had : a ≤ d) (hbd : b ≤ d) (hab : a*C=b*D) :
    (R.tiles.map (fun u => degree d a b t u * root u)).sum = scale d * a * root t := by
  have hp : 0 < root t := by unfold root; positivity
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [list_sum_mul]
  calc
    _ = (R.tiles.map (fun u => shared a b t u * scale d)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro u hu
      have H := degree_balance L R ht hu ha hb had hbd hab
      simpa only [Nat.mul_assoc,Nat.mul_comm (root u),Nat.mul_comm (scale d)] using H
    _ = (a*t.stop-a*t.start)*scale d := by
      rw [← list_sum_mul]
      congr 1
      apply R.part.row_mass
      rw [← hab]; exact Nat.mul_le_mul_left _ (L.part.tile_bounds ht).2
    _ = _ := by rw [Tile.stop,Nat.mul_add,Nat.add_sub_cancel_left,mass_sq]; ring

def cells (d i : ℕ) := Fin (layer d i).tiles.length

noncomputable def tile (d i : ℕ) (u : cells d i) := (layer d i).tiles.get u

theorem tile_mem {d i : ℕ} (u : cells d i) : tile d i u ∈ (layer d i).tiles :=
  List.get_mem _ _

noncomputable instance cellFintype (d i : ℕ) : Fintype (cells d i) := inferInstanceAs (Fintype (Fin _))

theorem layer_balance (d i : ℕ) (hi : i < d) (u : cells d i) :
    ∑ v : cells d (i+1), degree d (d-i) (i+1) (tile d i u) (tile d (i+1) v) * root (tile d (i+1) v) =
      scale d * (d-i) * root (tile d i u) := by
  have H := row_balance (layer d i) (layer d (i+1)) (tile_mem u)
      (a := d-i) (b := i+1) (by omega) (by omega) (by omega) (by omega)
      (by simpa only [Nat.mul_comm] using (Nat.choose_succ_right_eq d i).symm)
  rw [← List.ofFn_get (layer d (i+1)).tiles,List.map_ofFn,List.sum_ofFn] at H
  exact H

theorem layer_balance_back (d i : ℕ) (hi : i < d) (v : cells d (i+1)) :
    ∑ u : cells d i, degree d (d-i) (i+1) (tile d i u) (tile d (i+1) v) * root (tile d i u) =
      scale d * (i+1) * root (tile d (i+1) v) := by
  have H := row_balance (layer d (i+1)) (layer d i) (tile_mem v)
      (a := i+1) (b := d-i) (by omega) (by omega) (by omega) (by omega)
      (by simpa only [Nat.mul_comm] using Nat.choose_succ_right_eq d i)
  rw [← List.ofFn_get (layer d i).tiles,List.map_ofFn,List.sum_ofFn] at H
  rw [show (fun x : Tile => degree d (i+1) (d-i) (tile d (i+1) v) x * root x) =
      (fun x => degree d (d-i) (i+1) x (tile d (i+1) v) * root x) by funext x; rw [degree_symm]] at H
  exact H

end QuantumWalks.Transfer
