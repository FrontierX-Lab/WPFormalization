import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOrbitPositive

/-! Invariance of the leading cusp singularity under a change of holomorphic parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Liouville

open Metric

variable {a : ℂ} {q : ℂ → ℂ}

def CuspCoordinate (q : ℂ → ℂ) (a : ℂ) : Prop :=
  AnalyticAt ℂ q a ∧ q a = 0 ∧ deriv q a ≠ 0

namespace CuspCoordinate

theorem slope_limit (h : CuspCoordinate q a) :
    Tendsto (fun z => ‖q z / (z - a)‖) (𝓝[≠] a) (𝓝 ‖deriv q a‖) := by
  simpa only [slope_def_field, h.2.1, sub_zero] using
    h.1.differentiableAt.hasDerivAt.tendsto_slope.norm

theorem ne_zero (h : CuspCoordinate q a) : ∀ᶠ z in 𝓝[≠] a, q z ≠ 0 := by
  have ht := h.1.differentiableAt.hasDerivAt.tendsto_nhdsNE h.2.2
  rw [h.2.1] at ht
  exact ht.eventually self_mem_nhdsWithin

theorem shift_limit (a : ℂ) :
    Tendsto (fun z => Real.log ‖z - a‖) (𝓝[≠] a) atBot := by
  have ht := ((hasDerivAt_id' a).sub_const a).tendsto_nhdsNE one_ne_zero
  rw [sub_self] at ht
  exact Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp ht)

theorem log_limit (h : CuspCoordinate q a) :
    Tendsto (fun z => Real.log ‖q z‖ / Real.log ‖z - a‖) (𝓝[≠] a) (𝓝 1) := by
  have ht := ((h.slope_limit.log (norm_ne_zero_iff.mpr h.2.2)).div_atBot
    (shift_limit a)).add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [h.ne_zero, (shift_limit a).eventually (eventually_lt_atBot 0),
    self_mem_nhdsWithin] with z hz hs he
  have hd : z - a ≠ 0 := sub_ne_zero.mpr he
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hd), sub_div,
    div_self hs.ne, sub_add_cancel]
end CuspCoordinate

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
