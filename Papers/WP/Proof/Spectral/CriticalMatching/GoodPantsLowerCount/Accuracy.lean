import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The source error is fixed after a finite count cap and before all model
parameters and random surfaces. This does not assume an error/trial family. -/
noncomputable section
namespace WP.V5.Stage1.GoodPantsLowerCount
open Real

def trialAccuracy (b : ℝ) (K : ℕ) : ℝ := b/(2*(Real.sqrt K+1))

lemma trialAccuracy_pos (b : ℝ) (hb : 0<b) (K : ℕ) : 0<trialAccuracy b K := by
  unfold trialAccuracy
  positivity

lemma trialAccuracy_margin (b : ℝ) (hb : 0<b) (K k : ℕ) (hk : k≤K) :
    Real.sqrt k*(trialAccuracy b K/b)<1/2 := by
  have hs := Real.sqrt_le_sqrt (show (k:ℝ)≤K by exact_mod_cast hk)
  have hden : (0:ℝ)<2*(Real.sqrt K+1) := by positivity
  have he : Real.sqrt k*(trialAccuracy b K/b)=Real.sqrt k/(2*(Real.sqrt K+1)) := by
    unfold trialAccuracy
    field_simp
  rw [he]
  apply (div_lt_iff₀ hden).mpr
  nlinarith [Real.sqrt_nonneg (K:ℝ)]

end WP.V5.Stage1.GoodPantsLowerCount
