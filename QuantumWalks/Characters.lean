module

public import QuantumWalks.Connections
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace QuantumWalks.Mixing

instance frequencyDecEq : (n : ℕ) → DecidableEq (Frequency n)
  | 0 => inferInstanceAs (DecidableEq (Fin 32))
  | n+1 => letI := frequencyDecEq n
           inferInstanceAs (DecidableEq (Frequency n × Bool × Bool))

instance frequencyFintype : (n : ℕ) → Fintype (Frequency n)
  | 0 => inferInstanceAs (Fintype (Fin 32))
  | n+1 => letI : Fintype (Frequency n) := frequencyFintype n
           inferInstanceAs (Fintype (Frequency n × Bool × Bool))

theorem frequency_card (n : ℕ) : Fintype.card (Frequency n) = 32*4^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Frequency n × Bool × Bool) = _
    rw [Fintype.card_prod,Fintype.card_prod,ih]; simp; ring

def char : (n : ℕ) → Frequency n → Frequency n → ℤ
  | 0, y, x => seedChar y x
  | n+1, (y,e,f), (x,g,h) => char n y x * sign (e && g) * sign (f && h)

theorem char_sq (n : ℕ) (y x : Frequency n) : (char n y x)^2=1 := by
  induction n with
  | zero => exact sign_sq _
  | succ n ih =>
    rcases y with ⟨y,e,f⟩; rcases x with ⟨x,g,h⟩
    simp [char,mul_pow,sign_sq,ih]

theorem char_symm (n : ℕ) (y x : Frequency n) : char n y x = char n x y := by
  induction n with
  | zero => simp [char,seedChar,Bool.and_comm]
  | succ n ih =>
    rcases y with ⟨y,e,f⟩; rcases x with ⟨x,g,h⟩
    rw [char,char,ih y x,Bool.and_comm e g,Bool.and_comm f h]

private theorem sign_and_xor (a b c : Bool) :
    sign (a && xor b c) = sign (a && b) * sign (a && c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem seed_and_xor (i : ℕ) (x y z : Fin 32) (hi : i < 5) :
    ((plus 0 x z).val.testBit i && y.val.testBit i) =
      xor (x.val.testBit i && y.val.testBit i) (z.val.testBit i && y.val.testBit i) := by
  change (((x.val ^^^ z.val) % (2^5)).testBit i && _) = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_xor]
  cases x.val.testBit i <;> cases z.val.testBit i <;> cases y.val.testBit i <;> simp [hi]

private theorem signCount (l : List ℕ) (p : ℕ → Bool) :
    sign ((l.filter p).length % 2 == 1) = (l.map (fun i => sign (p i))).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : p i
    · simpa [h,sign] using ih
    · simp only [List.filter_cons,h,List.map_cons,List.prod_cons,ite_true,List.length_cons]
      rw [← ih]
      simp [sign]; split_ifs <;> omega

theorem char_plus (n : ℕ) (y x z : Frequency n) :
    char n y (plus n x z) = char n y x * char n y z := by
  induction n with
  | zero =>
    simp only [char,seedChar,signCount]
    rw [← List.prod_map_mul]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    rw [seed_and_xor i x y z (List.mem_range.mp hi)]
    cases x.val.testBit i <;> cases z.val.testBit i <;> cases y.val.testBit i <;> decide
  | succ n ih =>
    rcases x with ⟨x,a,b⟩; rcases z with ⟨z,c,d⟩; rcases y with ⟨y,e,f⟩
    simp only [plus,char,ih,sign_and_xor]; ring

theorem plus_cancel (n : ℕ) (x z : Frequency n) : plus n x (plus n x z) = z := by
  induction n with
  | zero =>
    change Fin 32 at x z
    apply Fin.ext
    have h : x.val ^^^ z.val < 2^5 := Nat.xor_lt_two_pow x.isLt z.isLt
    change x.val ^^^ z.val < 32 at h
    simp [plus,Nat.mod_eq_of_lt h,← Nat.xor_assoc,Nat.mod_eq_of_lt z.isLt]
  | succ n ih =>
    rcases x with ⟨x,a,b⟩; rcases z with ⟨z,c,d⟩
    simp [plus,ih]; rfl

theorem plus_origin (n : ℕ) (x : Frequency n) : plus n x (origin n)=x := by
  rw [← plus_self n x, plus_cancel]

theorem code_zero (n : ℕ) (x : Frequency n) : code n x=0 ↔ x=origin n := by
  induction n with
  | zero => exact ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩
  | succ n ih =>
    rcases x with ⟨x,e,f⟩
    change _ ↔ (x,e,f) = (origin n,false,false)
    cases e <;> cases f <;> simp [code,ih]

theorem transform_sum (n : ℕ) (F : Frequency n → ℤ) (y : Frequency n) :
    walsh n F y = ∑ x, char n y x * F x := by
  induction n with
  | zero =>
    change ((List.finRange 32).map _).sum = ∑ x : Fin 32, _
    rw [← List.ofFn_eq_map,List.sum_ofFn]; rfl
  | succ n ih =>
    rcases y with ⟨y,e,f⟩
    change _ = ∑ x : Frequency n × Bool × Bool, _
    simp only [walsh,ih,four,Fintype.sum_prod_type,Fintype.sum_bool,char]
    simp only [Bool.and_true,Bool.and_false,sign,Bool.false_eq_true,ite_false,mul_one] 
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring

theorem orthogonal (n : ℕ) (x z : Frequency n) :
    ∑ y, char n y x * char n y z = if x=z then (Fintype.card (Frequency n):ℤ) else 0 := by
  classical
  simp_rw [← char_plus, char_symm n _ (plus n x z)]
  have H := walsh_one n (plus n x z)
  rw [transform_sum] at H
  simp only [mul_one] at H
  have hz : code n (plus n x z)=0 ↔ x=z := by
    rw [code_zero]
    exact ⟨fun h => by simpa [plus_cancel,plus_origin] using (congrArg (plus n x) h).symm,
      fun h => h ▸ plus_self n z⟩
  simpa [hz,frequency_card] using H

theorem convolution (n : ℕ) (i : Channel) (x y : Frequency n) :
    ∑ z, connection n i (plus n x z) * char n y z =
      char n y x * i.entry (block n y) := by
  let shift : Frequency n ≃ Frequency n :=
    ⟨plus n x,plus n x,plus_cancel n x,plus_cancel n x⟩
  rw [← connection_transform,transform_sum,Finset.mul_sum]
  apply Fintype.sum_equiv shift
  intro z
  change _ = _ * (char n y (plus n x z) * _)
  dsimp [shift]
  rw [char_plus]
  nlinarith only [show char n y x * char n y x = 1 by simpa [sq] using char_sq n y x,
    show char n y x ^ 2 * (char n y z * connection n i (plus n x z)) =
      char n y z * connection n i (plus n x z) by rw [char_sq,one_mul]]

end QuantumWalks.Mixing
