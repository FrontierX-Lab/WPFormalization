import Papers.WP.Proof.Geometry.JointCarrierFlux.CyclicFlux
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The one-sided funnel flux of (X.5) may be extended by zero across
its waist. The exact physical speed bound survives this extension. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Stage1.JointCarrierFlux
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- Zero extension of the actual bounded funnel covector to the core side
of the existing cyclic chart, with the coordinate waist at t=0. -/
def extendedFunnelCovector (p v : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then p.1 ^ 2 / (1 + p.1 ^ 2) * v.1 + p.1 * v.2 else 0

/-- The extended form still has norm at most one in the same physical
chart. It has no term on the core side or at the waist. -/
theorem actual_extended_funnel_covector_bound (p v : ℝ × ℝ) :
    |extendedFunnelCovector p v| ≤
      ‖fderiv ℝ (fun q : ℝ × ℝ => ((planeCoordinates.symm q : ℍ) : ℂ)) p v‖ /
        (planeCoordinates.symm p).im := by
  unfold extendedFunnelCovector
  split_ifs with hp
  · exact cyclic_covector_abs_le_actual_chart_speed p v
  · simpa only [abs_zero] using
      div_nonneg (norm_nonneg _) (planeCoordinates.symm p).im_pos.le

/-- The original angular coefficient is t on the funnel and zero on the
core. Its weak t-derivative is exactly the funnel indicator. In particular
the integration-by-parts identity has no extra boundary term at the waist. -/
theorem actual_funnel_angular_coefficient_weak_derivative
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hSupport : HasCompactSupport f) :
    (∫ t : ℝ, extendedFunnelCovector (t, 0) (0, 1) * deriv f t) =
      -(∫ t in Ioi (0 : ℝ), f t) := by
  have hCut : (fun t : ℝ => extendedFunnelCovector (t, 0) (0, 1) * deriv f t) =
      (Ioi (0 : ℝ)).indicator (fun t => t * deriv f t) := by
    funext t
    by_cases ht : 0 < t <;> simp [extendedFunnelCovector, ht]
  rw [hCut, integral_indicator measurableSet_Ioi]
  let g (t : ℝ) := t * f t
  have hg : ContDiff ℝ 1 g := contDiff_id.mul hf
  have hG : HasCompactSupport g := by
    exact hSupport.mul_left (f := id)
  have hD : deriv g = fun t => f t + t * deriv f t := by
    funext t
    have hDeriv := (hasDerivAt_id t).mul (hf.differentiable one_ne_zero t).hasDerivAt
    change HasDerivAt g (1 * f t + t * deriv f t) t at hDeriv
    simpa only [one_mul] using hDeriv.deriv
  have hI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hSupport
  have hID : Integrable (fun t : ℝ => t * deriv f t) :=
    (continuous_id.mul hf.continuous_deriv_one).integrable_of_hasCompactSupport
      (hSupport.deriv.mul_left (f := id))
  have h := hG.integral_Ioi_deriv_eq hg 0
  rw [hD, integral_add hI.integrableOn hID.integrableOn] at h
  simp only [g, zero_mul, neg_zero] at h
  linarith

end WP.V5.Local.ConformalWitness.AnchoredHull
