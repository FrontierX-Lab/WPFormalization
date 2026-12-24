import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.DFTShift
import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.FrequencyBound

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount

lemma cycle_character_frequency (m : ℕ) [NeZero m] (k : ZMod m) :
    (2-ZMod.stdAddChar (-k)-ZMod.stdAddChar k : ℂ)=
      (cycleFrequencyValue m k.val:ℂ) := by
  let θ : ℝ := Real.pi*(k.val:ℝ)/(m:ℝ)
  have he : ZMod.stdAddChar k=Complex.exp (((2*θ:ℝ):ℂ)*Complex.I) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    congr 1
    dsimp only [θ]
    push_cast
    ring
  rw [AddChar.map_neg_eq_inv,he,←Complex.exp_neg]
  have hneg : -(((2*θ:ℝ):ℂ)*Complex.I)=((-(2*θ):ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [hneg,Complex.exp_mul_I,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
  have hcos := Real.cos_two_mul θ
  have htrig := Real.sin_sq_add_cos_sq θ
  rw [cycleFrequencyValue]
  change (2:ℂ)-((Real.cos (2*θ):ℂ)+((-Real.sin (2*θ):ℝ):ℂ)*Complex.I)-
    ((Real.cos (2*θ):ℂ)+(Real.sin (2*θ):ℂ)*Complex.I)=(4*Real.sin θ^2:ℝ)
  rw [show Real.cos (2*θ)=1-2*Real.sin θ^2 by nlinarith]
  push_cast
  ring

lemma dft_cycle_frequency (m : ℕ) [NeZero m] (f : ZMod m→ℂ) (k : ZMod m) :
    ZMod.dft (fun j => 2*f j-f (j-1)-f (j+1)) k=
      (cycleFrequencyValue m k.val:ℂ)*ZMod.dft f k := by
  rw [dft_cycle_difference,cycle_character_frequency]

end WP.V5.CoefficientsVolume.GraphCycleLowCount
