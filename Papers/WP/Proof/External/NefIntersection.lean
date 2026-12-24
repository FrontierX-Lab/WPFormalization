import Papers.WP.Proof.External.NefIntersectionData
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefAllGenera

/-! The original one-point nef realization from geometric DVV and
the all-genus mixed intersection inequalities on the common WP pairing. -/

set_option autoImplicit false
noncomputable section

namespace WP.External

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

@[blueprint "ext:nef-teissier"]
theorem classical_onepoint_nef_realization (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  exact (Cutting.classical_and_common_nef Sparse.Cubic.geometric_higher).1 P g hg

end WP.External
