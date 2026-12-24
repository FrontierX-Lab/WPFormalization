import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffInput
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCohomologyPairing

/-! The field in the common compact cohomology family, tested by marked cusp currents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External Physical.Holonomy.Goldman.Periods
variable {g n : ℕ} (h : WP.Stable g n)

def HasCuffClass (D : DMClasses.{0} g n) : Prop :=
  ∃ (e : D.Carrier = Carrier h) (c : DegreeTwo h),
    CuffClass h c ∧ cast e D.wpClass = DirectSum.of (charts h).C.evenClass 1 c

theorem stableData_cuff_class (hc : CuffClass h ((2 * Real.pi ^ 2) • logarithmic h)) :
    HasCuffClass h (stableData h) := by
  refine ⟨rfl, _, hc, ?_⟩
  change DirectSum.of (charts h).C.evenClass 1 (cuspClass h (smoothCusp h)) = _
  rw [cusp_comparison h _ (smoothCuspLaw h)]

theorem cohomologyData_cuff (hc : CuffInput h) : HasCuffClass h (cohomologyData g n) := by
  rw [cohomologyData_stable h]
  exact stableData_cuff_class h (cuff_class_of_readings hc)

theorem cohomologyData_calibrated (hc : CalibratedComparison h 0 (fun _ => le_rfl)) :
    HasCuffClass h (cohomologyData g n) := by
  rw [cohomologyData_stable h]
  exact stableData_cuff_class h (cuff_class_of_calibrated hc)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
