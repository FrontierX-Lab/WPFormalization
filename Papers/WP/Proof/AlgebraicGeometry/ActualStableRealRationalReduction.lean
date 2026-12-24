import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedValuedPrestable
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedGenericPushout
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedStableRationalReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedIrreducibleReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealCompactCriterion

/-! Stable reduction in genus zero, including arbitrary reducible marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open SepTree

/-- All marked rational trees extend over the same valuation ring with the
original ordering. The two cut marks are removed by the geometric pushout. -/
theorem rational_valuative (n : ℕ) : Valuative 0 n := by
  intro V K _ _ _ _ _ _ _ _ F
  apply StableBranchCover.extension_of_extends V F
  exact Cutting.stable_extension (StableBranchCover.line_extends V)
    (Cutting.Attached.glue (Attach.attached V K)) F

end WP.AlgebraicGeometry.MarkedCurves.StableReal
