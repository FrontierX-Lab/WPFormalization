import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveBuffer

/-! Exact cutoff of the original filled metric ball at a strict
physical path buffer. The original area is restricted to the same ball. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Cutting the true filled source beyond the strict path buffer
preserves the chosen rooted ball, its actual pair distances, and its
original new-area measure. -/
theorem actual_filled_ball_preserved_in_buffer
    (p : FilledPoint C.lift.group) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) :
    let M := sourcePointed C p
    let G := sourceGeometry C p
    letI : MetricSpace M := M.metric
    letI := G.charts
    ∀ U : Set M, Metric.ball M.root (3 * R + ρ) ⊆ U →
      let B := {x | intrinsicEDistWithin G.weight U M.root x ≤ ENNReal.ofReal R}
      B = Metric.closedBall M.root R ∧
        (∀ x ∈ B, ∀ y ∈ B, intrinsicEDistWithin G.weight U x y = ENNReal.ofReal (dist x y)) ∧
        (M.measure.restrict U).restrict B = M.measure.restrict (Metric.closedBall M.root R) := by
  intro M G U hU B
  let := M.metric
  let := M.measurable
  let := M.borel
  obtain ⟨hSet, hPair⟩ := closedBall_eq_intrinsicWithin_and_same_pair_dist
    M G.toConformalRealization M.root U hR hρ hU
  change B = Metric.closedBall M.root R at hSet
  refine ⟨hSet, ?_, ?_⟩
  · rw [hSet]
    exact hPair
  · rw [hSet, Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet]
    have hIncl : Metric.closedBall M.root R ⊆ U := by
      apply (Metric.closedBall_subset_ball ?_).trans hU
      linarith
    rw [inter_eq_left.mpr hIncl]

end WP.V5.Spectral.ActualFilledNormal
