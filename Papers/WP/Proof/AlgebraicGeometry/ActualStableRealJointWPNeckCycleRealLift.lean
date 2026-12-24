import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRealCorrection

/-! The regular unit phase has a real correction with invariant offset. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


theorem corrected_lift {Y : Type} [TopologicalSpace Y] (b : Y → ℝ → Y)
    (z : Y → ℂ) (B : Y → ℝ) (w : Y → ℂ) :
    ∃ D : Y → ℝ, ∀ y, ContinuousAt B y →
      ContinuousAt (fun u => unitPhase (z u) (B u)) y → ‖unitPhase (z y) (B y)‖ = 1 →
      ContinuousAt w y → ‖w y‖ = 1 → ‖w y - unitPhase (z y) (B y)‖ ≤ 1 / 2 →
      ContinuousAt D y ∧ unitPhase (z y) (D y) = w y ∧
      ∀ a, w (b y a) / unitPhase (z (b y a)) (B (b y a)) = w y / unitPhase (z y) (B y) →
        D (b y a) - B (b y a) = D y - B y := by
  refine ⟨fun y => realCorrection (z y) (B y) (w y),?_⟩
  intro y hB hc hf hc' hw hd
  exact ⟨realCorrection_continuous (z := z) hB hc hf hc' hw hd,
    realCorrection_eq hf hw hd,fun _ h => realCorrection_shift h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
