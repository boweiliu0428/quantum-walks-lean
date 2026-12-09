module

public import QuantumWalks.Blocks

@[expose] public section

namespace QuantumWalks.Mixing

noncomputable section
def eigenvalue (p : Block) (e : Bool) : ℝ :=
  (p.tr + (sign e : ℝ)*Real.sqrt p.disc)/2

def projector (p : Block) (e a b : Bool) : ℝ :=
  let s : ℝ := sign e
  let r := Real.sqrt p.disc
  if a=b then (1+s*(if a then (p.c:ℝ)-p.a else (p.a:ℝ)-p.c)/r)/2
  else s*p.b/r

def coeff (p : Block) (a b : Bool) : ℝ := (channelEntry p a b : ℤ)
where channelEntry (p : Block) (a b : Bool) : ℤ :=
  if a=b then (if a then p.c else p.a) else p.b

theorem disc_pos (n : ℕ) (y : Frequency n) : 0 < (block n y).disc := by
  have hb := (block_parity n y).2.2
  have hb' : (block n y).b ≠ 0 := by omega
  unfold Block.disc; positivity

theorem eigenvalue_root {p : Block} (h : 0 < p.disc) (e : Bool) :
    Root p (2 * eigenvalue p e) := by
  unfold Root eigenvalue
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ p.disc by exact_mod_cast h.le)
  cases e <;> norm_num [sign] <;> nlinarith

theorem eigenvalue_injective (n : ℕ) :
    Function.Injective (fun i : Frequency n × Bool => eigenvalue (block n i.1) i.2) := by
  rintro ⟨y,e⟩ ⟨z,f⟩ H
  have hy := eigenvalue_root (disc_pos n y) e
  have hz := eigenvalue_root (disc_pos n z) f
  change eigenvalue (block n y) e = eigenvalue (block n z) f at H
  rw [H] at hy
  have h := shared_root hy hz
  subst z
  have hr := Real.sqrt_pos.mpr (show (0:ℝ) < (block n y).disc by exact_mod_cast disc_pos n y)
  cases e <;> cases f <;> simp [eigenvalue,sign] at H ⊢ <;> linarith

theorem projector_sum (p : Block) (a b : Bool) :
    projector p false a b + projector p true a b = if a=b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [projector,sign] <;> ring

theorem projector_action {p : Block} (hd : 0 < p.disc) (e a b : Bool) :
    coeff p a false * projector p e false b + coeff p a true * projector p e true b =
    eigenvalue p e * projector p e a b := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ p.disc by exact_mod_cast hd.le)
  have hp := Real.sqrt_pos.mpr (show (0:ℝ) < p.disc by exact_mod_cast hd)
  generalize hr : Real.sqrt (p.disc:ℝ) = r at *
  dsimp [Block.disc] at hs
  push_cast at hs
  cases e <;> cases a <;> cases b <;>
    norm_num [coeff,coeff.channelEntry,projector,eigenvalue,Block.tr,sign,hr] <;>
    field_simp <;> nlinarith [hs]

def bias (p : Block) : ℝ := ((p.a:ℝ)-p.c)^2/(p.disc:ℝ)

theorem projector_squares {p : Block} (hd : 0 < p.disc) (a b : Bool) :
    projector p false a b ^ 2 + projector p true a b ^ 2 =
      (1 + (if a=b then bias p else -bias p))/2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ p.disc by exact_mod_cast hd.le)
  have hp := Real.sqrt_pos.mpr (show (0:ℝ) < p.disc by exact_mod_cast hd)
  generalize hr : Real.sqrt (p.disc:ℝ) = r at *
  have ht : (p.disc:ℝ) = ((p.a:ℝ)-p.c)^2 + 4*(p.b:ℝ)^2 := by simp [Block.disc]
  cases a <;> cases b <;> norm_num [projector,bias,sign,hr] <;> rw [← hs] <;>
    field_simp <;> nlinarith [show r^2 = ((p.a:ℝ)-p.c)^2+4*(p.b:ℝ)^2 from hs.trans ht,
      congrArg (fun t : ℝ => r^2 * t) (hs.trans ht)]

end
end QuantumWalks.Mixing
