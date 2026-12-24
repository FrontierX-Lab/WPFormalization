import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraded
import Papers.WP.Proof.External.Classical.ActualCurvePullbackTests

/-! A closed representative of the descended class, with its chart formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped DirectSum
open WP.Geometry.Cohomology
namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.LocalMap

variable {I J A B : Type} {d e : ℕ}
  {C : OpenSmoothChartArrows I A (RealModel e)}
  {D : OpenSmoothChartArrows J B (RealModel d)}
  (F : LocalMap C D)

def closed (n : ℕ) (α : D.closedForms n) : C.closedForms n :=
  ((F.closed_bijective n).2 (F.forget.pullbackClosed n α)).choose

theorem restrict_closed (n : ℕ) (α : D.closedForms n) :
    F.restrict.pullbackClosed n (F.closed n α) = F.forget.pullbackClosed n α :=
  ((F.closed_bijective n).2 (F.forget.pullbackClosed n α)).choose_spec

theorem closed_val (n : ℕ) (α : D.closedForms n) :
    (F.closed n α).val.val = (F.forget.pullbackForm α.val).val := by
  rw [← F.restrict_val (F.closed n α).val]
  exact congrArg (fun a : F.refined.closedForms n => a.val.val) (F.restrict_closed n α)

theorem closed_apply (n : ℕ) (α : D.closedForms n) (i : I) {z : RealModel e}
    (hz : z ∈ C.chart i) :
    (F.closed n α).val.val i z =
      (α.val.val (F.onIndex i) (F.onChart i z)).compContinuousLinearMap
        (fderiv ℝ (F.onChart i) z) := by
  rw [F.closed_val]
  exact F.forget.pullbackForm_apply α.val i hz

set_option maxHeartbeats 1400000 in
-- Identify the two quotient representatives on the refined diagram.
theorem quotient_mk (i : ℕ) (α : D.closedForms (2 * i)) :
    F.quotient i ((D.exactForms (2 * i)).mkQ α) =
      (C.exactForms (2 * i)).mkQ (F.closed _ α) := by
  apply (F.quotient_bijective (2 * i)).1
  rw [F.quotient_spec,F.restrict.pullbackQuotient_mk,F.restrict_closed,
    F.forget.pullbackQuotient_mk]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.LocalMap
