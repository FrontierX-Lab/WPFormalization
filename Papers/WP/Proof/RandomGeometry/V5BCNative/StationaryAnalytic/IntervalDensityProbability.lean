import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-! Turning a literal continuous nonnegative interval density of mass one
into a probability measure; no Markov or stationary property is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open MeasureTheory Set

lemma interval_density_probability (f:ℝ→ℝ) (L:ℝ) (hL:0≤L)
    (hc:ContinuousOn f (Icc 0 L)) (hn:∀t∈Icc 0 L,0≤f t)
    (hm:(∫t:ℝ in 0..L,f t)=1) :
    IsProbabilityMeasure ((volume.restrict (Ico 0 L)).withDensity (fun t=>ENNReal.ofReal (f t))) := by
  apply isProbabilityMeasure_iff.mpr
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hi:Integrable f (volume.restrict (Ico 0 L)):=
    hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hnn:0≤ᵐ[volume.restrict (Ico 0 L)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact hn t ⟨ht.1,ht.2.le⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi hnn,
    integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le hL,hm]
  norm_num

end WP.V5.Brownian.StationaryAnalytic
