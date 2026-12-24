import Papers.WP.Proof.Geometry.ProperCostContinuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Borel radius costs, from right-neighborhood measurability in Mathlib. -/
noncomputable section
namespace WP.V5.MeasuredGeometry.ProperCosts
open Set Filter MeasureTheory
open scoped Topology NNReal

theorem measurable_of_right_continuous (f : ℝ≥0 → ℝ)
    (hf : ∀ r, ContinuousWithinAt f (Ici r) r) : Measurable f := by
  apply measurable_of_isOpen
  intro s hs
  apply MeasurableSet.of_mem_nhdsGT
  intro r hr
  have h : Tendsto f (𝓝[>] r) (𝓝 (f r)) := (hf r).mono Ioi_subset_Ici_self
  exact h.eventually (hs.mem_nhds hr)

theorem ball_ghp_measurable (X Y : ProperPointedMeasured) :
    Measurable (fun r : ℝ≥0 => compactGHP
      (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r)) :=
  measurable_of_right_continuous _ (ball_ghp_right_continuous X Y)

theorem ball_gp_measurable (X Y : ProperPointedMeasured) :
    Measurable (fun r : ℝ≥0 => compactGP
      (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r)) :=
  measurable_of_right_continuous _ (ball_gp_right_continuous X Y)

end WP.V5.MeasuredGeometry.ProperCosts
