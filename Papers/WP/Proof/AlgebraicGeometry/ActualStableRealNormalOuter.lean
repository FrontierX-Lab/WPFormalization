import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWidth

/-! The fixed-point interval and two oriented return gaps give the exterior kernel. -/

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
open scoped ENNReal

variable {A : SL(2, ℝ)} {x : ℝ}

def farTip (A : SL(2, ℝ)) := Real.log ((A 0 0 - (rate A)⁻¹) / A 1 0)

theorem outer_width (H : neighbors A x) :
    leftTip A - farTip A + 2 * (rightTip A x - leftTip A) =
      fourMarkedBoundaryGap x (traceLength A) (traceLength (slide A (-x))) := by
  have he : tau A = (rate A)⁻¹ + ((rate A)⁻¹)⁻¹ := by
    rw [inv_inv, add_comm]
    exact H.left_spec.2
  rw [show leftTip A - farTip A + 2 * (rightTip A x - leftTip A) =
      rightTip A x - farTip A + (rightTip A x - leftTip A) by ring,
    farTip, half_gap H (inv_pos.mpr (rate_pos A)) he (left_pos H).2,
    leftTip, half_gap H (rate_pos A) H.left_spec.2 (left_pos H).1,
    fourMarkedBoundaryGap_eq_gapLogarithms]
  simp only [fourMarkedGapLogarithm, rate, ← exp_neg, ← exp_add]
  ring_nf

theorem return_volume (H : neighbors A x) :
    volume {s | visible A x s} =
      ENNReal.ofReal (fourMarkedBoundaryGap x 0
        (traceLength A + traceLength (slide A (-x))) / 2) := by
  rw [visible_interval H, Real.volume_Ioo, return_width H]

theorem outer_volume (H : neighbors A x) :
    volume (Ioo (farTip A) (leftTip A)) + 2 * volume {s | visible A x s} =
      ENNReal.ofReal (fourMarkedBoundaryGap x (traceLength A) (traceLength (slide A (-x)))) := by
  have hn := fourMarkedBoundaryGap_nonneg x 0
    (traceLength A + traceLength (slide A (-x))) H.length.le
  have hc := H.signs.2.2.1
  have ht : farTip A ≤ leftTip A := by
    apply Real.log_le_log (div_pos (left_pos H).2 hc)
    apply div_le_div_of_nonneg_right _ hc.le
    exact sub_le_sub_left (H.left_spec.1.trans ((one_le_inv₀ (rate_pos A)).mpr H.left_spec.1)) _
  rw [visible_interval H, Real.volume_Ioo, Real.volume_Ioo, ← outer_width H,
    ENNReal.ofReal_add (sub_nonneg.mpr ht)
      (by rw [return_width H]; positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end WP.Geometry.HyperbolicGaps.Normal
