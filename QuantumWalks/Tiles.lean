module

public import Mathlib.Tactic

@[expose] public section

namespace QuantumWalks.Transfer

structure Tile where
  start : ℕ
  level : ℕ
deriving DecidableEq

def Tile.mass (t : Tile) := 4^t.level
def Tile.stop (t : Tile) := t.start + t.mass
def Tile.dilate (t : Tile) : Tile := ⟨4*t.start,t.level+1⟩

@[simp] theorem mass_dilate (t : Tile) : t.dilate.mass = 4*t.mass := by
  simp [Tile.mass, Tile.dilate, pow_succ, Nat.mul_comm]

@[simp] theorem stop_dilate (t : Tile) : t.dilate.stop = 4*t.stop := by
  simp [Tile.stop, Tile.dilate, Tile.mass, pow_succ]; ring

inductive Partition : ℕ → ℕ → List Tile → Prop where
  | nil (s) : Partition s s []
  | cons {t b ts} : Partition t.stop b ts → Partition t.start b (t :: ts)

theorem Partition.append {a b c : ℕ} {ts us : List Tile} (h : Partition a b ts)
    (k : Partition b c us) : Partition a c (ts ++ us) := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

theorem Partition.dilate {a b : ℕ} {ts : List Tile} (h : Partition a b ts) :
    Partition (4*a) (4*b) (ts.map Tile.dilate) := by
  induction h with
  | nil => exact .nil _
  | @cons t b ts _ ih =>
    apply Partition.cons (t := t.dilate)
    simpa using ih

def units (s : ℕ) : ℕ → List Tile
  | 0 => []
  | n+1 => units s n ++ [⟨s+n,0⟩]

theorem units_partition (s n : ℕ) : Partition s (s+n) (units s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    apply ih.append
    exact Partition.cons (t := ⟨s+n,0⟩) (.nil _)

@[simp] theorem units_length (s n : ℕ) : (units s n).length = n := by
  induction n <;> simp [units, *]

theorem units_mem {t : Tile} {s n : ℕ} (ht : t ∈ units s n) :
    t.level = 0 ∧ s ≤ t.start ∧ t.start < s+n := by
  induction n with
  | zero => simp [units] at ht
  | succ n ih =>
    simp only [units, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · have := ih ht; omega
    · exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩

/-- Integer form of the two tail bounds, with enough slack to iterate. -/
def Good (C : ℕ) (t : Tile) : Prop :=
  t.mass ∣ t.start ∧ t.mass + 3*t.stop ≤ 3*C+1 ∧ 3*C+4 ≤ 16*t.mass+3*t.start

theorem good_dilate {C r : ℕ} {t : Tile} (h : Good C t) (hr : 1 ≤ r) (hr' : r ≤ 4) :
    Good (4*C+r) t.dilate := by
  rcases h with ⟨ha,hb,hc⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [Tile.dilate, Tile.mass, pow_succ, Nat.mul_comm] using Nat.mul_dvd_mul_left 4 ha
  · rw [mass_dilate, stop_dilate]; omega
  · rw [mass_dilate]; change _ ≤ _ + 3*(4*t.start); omega

/-- A bounded-fuel implementation of the bijective-base-four tiling.
The caller supplies enough digits for the mass. -/
def ordinary : ℕ → ℕ → List Tile
  | 0, _ => []
  | _+1, 0 => []
  | h+1, n+1 => (ordinary h (n/4)).map Tile.dilate ++ units (4*(n/4)) (n%4+1)

/-- Bijective base four gives a tiling by aligned squares with linearly
many tiles in the bit length of C. This includes C = 0. -/
theorem tiling_spec (h C : ℕ) (hC : C < 4^h) :
    Partition 0 C (ordinary h C) ∧ (ordinary h C).length ≤ 4*h ∧ ∀ t ∈ ordinary h C, Good C t := by
  induction h generalizing C with
  | zero =>
    have : C = 0 := by simpa using hC
    subst C
    exact ⟨.nil _, by simp [ordinary], by simp [ordinary]⟩
  | succ h ih =>
    cases C with
    | zero => exact ⟨.nil _, by simp [ordinary], by simp [ordinary]⟩
    | succ n =>
      let q := n/4
      let r := n%4+1
      have hqr : n+1 = 4*q+r := by dsimp [q,r]; omega
      have hr : 1 ≤ r := by dsimp [r]; omega
      have hr' : r ≤ 4 := by dsimp [r]; omega
      have hq : q < 4^h := by rw [pow_succ] at hC; dsimp [q]; omega
      obtain ⟨hp,hl,hg⟩ := ih q hq
      let ts := ordinary h q
      change Partition 0 (n+1) (ts.map Tile.dilate ++ units (4*q) r) ∧ _
      refine ⟨?_, ?_, ?_⟩
      · exact hqr ▸ hp.dilate.append (units_partition _ _)
      · change (ts.map Tile.dilate ++ units (4*q) r).length ≤ _
        simp [ts]; omega
      · intro t ht
        change t ∈ ts.map Tile.dilate ++ units (4*q) r at ht
        rw [hqr]
        rw [List.mem_append] at ht
        rcases ht with ht | ht
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
          exact good_dilate (hg v hv) hr hr'
        · obtain ⟨hz,hs,he⟩ := units_mem ht
          simp [Good, Tile.stop, Tile.mass, hz]
          omega

/-- A common point in two scaled tiles bounds the ratio of their masses.
The right endpoint can be used as well as an interior point. -/
theorem overlap_ratio {C D a b d x : ℕ} {t u : Tile}
    (ht : Good C t) (hu : Good D u) (hab : a*C=b*D)
    (ha : 0<a) (hb : b ≤ a*d)
    (hx : b*u.start ≤ x) (hy : x ≤ a*t.stop) :
    t.mass ≤ (16*d+1)*u.mass := by
  have h1 := Nat.mul_le_mul_left a ht.2.1
  have h2 := Nat.mul_le_mul_left b hu.2.2
  have h3 := Nat.mul_le_mul_right u.mass hb
  have hm : 1 ≤ u.mass := Nat.one_le_pow _ _ (by decide)
  have h4 := Nat.mul_le_mul_left a hm
  apply Nat.le_of_mul_le_mul_left (c := a)
  · nlinarith only [h1,h2,h3,h4,hab,hx,hy]
  · exact ha

end QuantumWalks.Transfer
