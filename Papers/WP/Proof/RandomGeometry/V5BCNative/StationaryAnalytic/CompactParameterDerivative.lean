import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Differentiation of a literal compact parameter integral. The dominating
bound is produced from joint continuity on a compact product. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open MeasureTheory Set Filter Metric
open scoped Topology

lemma complex_compact_parameter_integral (F F':ℂ→ℝ→ℂ)
    (hF:Continuous (fun p:ℂ×ℝ=>F p.1 p.2))
    (hF':Continuous (fun p:ℂ×ℝ=>F' p.1 p.2))
    (hd:∀ z:ℂ,∀ t:ℝ,HasDerivAt (fun w:ℂ=>F w t) (F' z t) z)
    (a b:ℝ) (z:ℂ) :
    HasDerivAt (fun w:ℂ=>∫ t:ℝ in a..b,F w t) (∫ t:ℝ in a..b,F' z t) z := by
  have hslice (w:ℂ):Continuous (F w):=hF.comp (continuous_const.prodMk continuous_id)
  have hslice' (w:ℂ):Continuous (F' w):=hF'.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩:=((isCompact_closedBall z 1).prod (isCompact_uIcc : IsCompact (uIcc a b))).bddAbove_image hF'.norm.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=F') (bound:=fun _=>C) (ball_mem_nhds z zero_lt_one)
    ?_ ((hslice z).intervalIntegrable a b) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards with w
    exact (hslice w).aestronglyMeasurable
  · exact (hslice' z).aestronglyMeasurable
  · filter_upwards with t ht w hw
    apply hC
    exact ⟨(w,t),⟨ball_subset_closedBall hw,uIoc_subset_uIcc ht⟩,rfl⟩
  · filter_upwards with t ht w hw
    exact hd w t

end WP.V5.Brownian.StationaryAnalytic
