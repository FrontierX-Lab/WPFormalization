import Papers.WP.Proof.Geometry.ActualFilledNormal.StockAreaTransport
import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasMeasure
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole

/-! Actual filled balls within one transported cap chart retain their
original ambient distance and unnormalized measure on the second surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance stockBallFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance stockBallFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance stockBallSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance stockBallSecondFree : IsCancelSMul D.lift.group ℍ := D.free
local instance stockBallFirstMeasure : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance stockBallSecondMeasure : MeasurableSpace (FilledPoint D.lift.group) := borel _

/-- Exact cross-surface equality of the genuine measured filled ball in a
single physical cap, with its full ambient path buffer. -/
theorem actualStockCuspMap_rooted_measured_ball
    (j : Fin C.atlas.count) (k : Fin D.atlas.count) (L : ℂ ≃ₗᵢ[ℝ] ℂ)
    (p : FilledPoint C.lift.group) (R : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) :
    let e := actualStockCuspMap C D j k L
    let X := sourcePointed C p
    let Y := sourcePointed D (e p)
    letI : MetricSpace X := X.metric
    letI : MetricSpace Y := Y.metric
    ball X.root (3 * (R : ℝ) + ρ) ⊆ e.source →
    ball Y.root (3 * (R : ℝ) + ρ) ⊆ e.target →
    RootedMeasuredIsometry (closedBallSpace X.toPointedMeasured R)
      (closedBallSpace Y.toPointedMeasured R) := by
  intro e X Y hX hY
  apply filled_atlas_closedBall_measured_isometry_of_buffers C D p (e p) e rfl
    (actualStockCuspMap_tensor C D j k L) (actualStockCuspMap_tensor_symm C D j k L) R hρ hX hY
  change ((areaMeasure (actualWeight C)).restrict e.source).map e =
    (areaMeasure (actualWeight D)).restrict e.target
  rw [actual_weight_area_eq_modified_measure C,actual_weight_area_eq_modified_measure D]
  exact actualStockCuspMap_area C D j k L

end WP.V5.Spectral.ActualFilledNormal
