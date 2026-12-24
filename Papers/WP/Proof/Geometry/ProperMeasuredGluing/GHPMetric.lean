import Papers.WP.Proof.Geometry.ProperMeasuredGluing.MeasuredLimit
import Papers.WP.Proof.Geometry.ProperMeasuredZero.QuotientCosts

/-! Complete original proper GHP separation/metric claims. GP remains a
separate support-level reconstruction and is not inferred by term deletion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.MeasuredGeometry.ProperGluing
open Set MeasureTheory

 theorem localGHP_zero_iff_measured_isometry (X Y : ProperPointedMeasured) :
    localGHP X Y = 0 ↔ RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured := by
  constructor
  · intro h
    exact measured_isometry_of_ae_balls X Y ((ProperZero.localGHP_zero_iff_ae_ball_isometry X Y).mp h)
  · exact ProperZero.localGHP_zero_of_measured_isometry X Y

/-- Full exact original GHP metric telescope, with its original quotient,
SUM compact cost and representative infimum. No isometry or metric law is
an incoming parameter. -/
theorem localGHP_metric_axioms_proved :
    (∀ x y, 0 ≤ localGHPDistance x y) ∧
    (∀ x y, localGHPDistance x y = localGHPDistance y x) ∧
    (∀ x y z, localGHPDistance x z ≤ localGHPDistance x y + localGHPDistance y z) ∧
    (∀ x y, localGHPDistance x y = 0 ↔ x = y) := by
  refine ⟨ProperZero.properGHP_cost_nonneg, ProperZero.properGHP_cost_symm,
    ProperZero.properGHP_cost_triangle, ?_⟩
  intro x y
  induction x using Quot.ind with | mk X =>
    induction y using Quot.ind with | mk Y =>
      change localGHPDistance (toProperGHP X) (toProperGHP Y) = 0 ↔ toProperGHP X = toProperGHP Y
      rw [ProperZero.properGHP_representative_inf_eq]
      exact (localGHP_zero_iff_measured_isometry X Y).trans
        (ProperZero.proper_quotient_relation_bridges X Y).1.symm

end WP.V5.MeasuredGeometry.ProperGluing
