import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalEndpoints
import Papers.WP.Proof.Local.GenuineCutModuli.ActualFourMarkedBoundaryMoments

/-! The return interval has width half the Mirzakhani internal boundary kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar

open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.GenuineChildCut Real

variable {A : SL(2, ℝ)} {x : ℝ}

private theorem ratio (a d q u v : ℝ) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (h : a + d = u + u⁻¹) (h' : -(a / q + d * q) = v + v⁻¹) :
    (a + q * v) * (1 + q⁻¹ * u * v) = (a - u) * (1 + q * u * v) := by
  have e : a * q - a / q = q * (u + u⁻¹) + (v + v⁻¹) := by
    linear_combination q * h + h'
  have f : a * q * u * v - (a / q) * u * v =
      q * u ^ 2 * v + q * v + u * v ^ 2 + u := by
    linear_combination u * v * e + q * v * mul_inv_cancel₀ hu.ne' + u * mul_inv_cancel₀ hv.ne'
  rw [div_eq_mul_inv] at f
  linear_combination -f + u * v ^ 2 * mul_inv_cancel₀ hq.ne'

theorem neighbors.shifted (H : neighbors A x) :
    -(A 0 0 / exp (x / 2) + A 1 1 * exp (x / 2)) =
      rate (slide A (-x)) + (rate (slide A (-x)))⁻¹ := by
  obtain ⟨e, _, _, f⟩ := slide_entries A (-x)
  have h := H.right_spec.2
  rw [tau, e, f, neg_div, exp_neg, div_inv_eq_mul, ← div_eq_mul_inv] at h
  exact h

theorem half_gap (H : neighbors A x) {u : ℝ} (hu : 0 < u) (he : tau A = u + u⁻¹)
    (ha : 0 < A 0 0 - u) :
    rightTip A x - log ((A 0 0 - u) / A 1 0) =
      log (1 + exp (x / 2) * u * rate (slide A (-x))) -
      log (1 + (exp (x / 2))⁻¹ * u * rate (slide A (-x))) := by
  obtain ⟨h₁, _, h₂, _⟩ := H.signs
  have hv := rate_pos (slide A (-x))
  rw [rightTip, ← log_div (by positivity) (by positivity),
    ← log_div (by positivity) (by positivity), div_div_div_cancel_right₀ h₂.ne']
  apply congrArg log
  rw [div_eq_div_iff ha.ne' (by positivity), mul_comm _ (A 0 0 - u)]
  exact ratio _ _ _ _ _ (exp_pos _) hu hv he H.shifted

theorem return_width (H : neighbors A x) :
    rightTip A x - leftTip A =
      fourMarkedBoundaryGap x 0 (traceLength A + traceLength (slide A (-x))) / 2 := by
  rw [leftTip, half_gap H (rate_pos A) H.left_spec.2 (left_pos H).1,
    fourMarkedBoundaryGap_eq_gapLogarithms]
  simp only [add_zero, sub_zero, fourMarkedGapLogarithm, rate, ← exp_neg, ← exp_add]
  ring_nf

end WP.Geometry.HyperbolicGaps.Normal
