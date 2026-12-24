import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPActualFields

/-! Compatibility of the original projections with the geometric intersection construction. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External

theorem joint_classes_projection (b : Descendant.PrimitiveBoundary) :
    (geometricIntersection b).classes = cohomologyData := rfl

theorem joint_classes_actual (b : Descendant.PrimitiveBoundary) (g n : ℕ) (h : WP.Stable g n) :
    let D := (geometricIntersection b).classes g n
    D = stableData h ∧ HasCuffClass h D ∧ D.wpClass = (2 * Real.pi ^ 2) • D.kappa₁ := by
  rw [joint_classes_projection]
  exact ⟨(actual_dm_pairing h).1, actual_wolpert h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
