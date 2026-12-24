import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Cofinal

/-! Exact first three class-cost laws, proved without assuming separation.
The unresolved global isometry reconstruction is not asserted as a metric law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.MeasuredGeometry.ProperZero
open Set MeasureTheory

 theorem properGHP_cost_nonneg (x y : ProperGHP) : 0 ≤ localGHPDistance x y := by
  induction x using Quot.ind with | mk X =>
    induction y using Quot.ind with | mk Y =>
      change 0 ≤ localGHPDistance (toProperGHP X) (toProperGHP Y)
      rw [properGHP_representative_inf_eq]
      exact localGHP_nonneg X Y

 theorem properGHP_cost_symm (x y : ProperGHP) :
    localGHPDistance x y = localGHPDistance y x := by
  induction x using Quot.ind with | mk X =>
    induction y using Quot.ind with | mk Y =>
      change localGHPDistance (toProperGHP X) (toProperGHP Y) =
        localGHPDistance (toProperGHP Y) (toProperGHP X)
      rw [properGHP_representative_inf_eq, properGHP_representative_inf_eq]
      exact localGHP_symm X Y

 theorem properGHP_cost_triangle (x y z : ProperGHP) :
    localGHPDistance x z ≤ localGHPDistance x y + localGHPDistance y z := by
  induction x using Quot.ind with | mk X =>
    induction y using Quot.ind with | mk Y =>
      induction z using Quot.ind with | mk Z =>
        change localGHPDistance (toProperGHP X) (toProperGHP Z) ≤
          localGHPDistance (toProperGHP X) (toProperGHP Y) +
          localGHPDistance (toProperGHP Y) (toProperGHP Z)
        rw [properGHP_representative_inf_eq, properGHP_representative_inf_eq,
          properGHP_representative_inf_eq]
        exact localGHP_triangle X Y Z

 theorem properGHP_cost_zero_iff_ae_ball_isometry (X Y : ProperPointedMeasured) :
    localGHPDistance (toProperGHP X) (toProperGHP Y) = 0 ↔
      ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), RootedMeasuredIsometry
        (closedBallSpace X.toPointedMeasured r.toNNReal)
        (closedBallSpace Y.toPointedMeasured r.toNNReal) := by
  rw [properGHP_representative_inf_eq]
  exact localGHP_zero_iff_ae_ball_isometry X Y

end WP.V5.MeasuredGeometry.ProperZero
