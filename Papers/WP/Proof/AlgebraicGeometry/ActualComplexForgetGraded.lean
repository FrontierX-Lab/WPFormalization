import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLineChern
import Papers.WP.Proof.External.Classical.ActualCurvePullbackTests

/-! The graded comparison and fibre degree tests for maps defined by local overlap germs. -/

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
  (T : C.evenClass e →ₗ[ℝ] ℝ) (U : D.evenClass d →ₗ[ℝ] ℝ)
  (hd : e = d + 1)


def quotient (i : ℕ) : D.evenClass i →ₗ[ℝ] C.evenClass i :=
  (LinearEquiv.ofBijective (F.restrict.pullbackQuotient (2 * i))
    (F.quotient_bijective _)).symm.toLinearMap.comp (F.forget.pullbackQuotient (2 * i))

theorem quotient_spec (i : ℕ) (x : D.evenClass i) :
    F.restrict.pullbackQuotient (2 * i) (F.quotient i x) =
      F.forget.pullbackQuotient (2 * i) x :=
  (LinearEquiv.ofBijective _ (F.quotient_bijective (2 * i))).apply_symm_apply _

set_option maxHeartbeats 1400000 in
-- Compare the two graded pullbacks after restriction to the same arrow germs.
theorem pull_of (i : ℕ) (x : D.evenClass i) :
    F.pull (DirectSum.of D.evenClass i x) = DirectSum.of C.evenClass i (F.quotient i x) := by
  apply F.ring_bijective.1
  rw [F.pull_apply,F.forget.evenRingPullback_of,F.restrict.evenRingPullback_of]
  exact congrArg (DirectSum.of F.refined.evenClass i) (F.quotient_spec i x).symm

include hd

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- Use the quotient realization of the source and target component projections.
theorem integral_pullback_zero (a : D.evenCohomologyRing) :
    C.integrateEven e T (F.pull a) = 0 := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | of i x =>
    rw [F.pull_of]
    by_cases he : i = e
    · have h : Module.finrank ℝ (Fin (2 * d) → ℝ) < 2 * i := by
        rw [Module.finrank_pi, Fintype.card_fin]
        omega
      rw [(D.evenClass_subsingleton h).elim x 0, map_zero, map_zero, map_zero]
    · exact C.integrateEven_off T _ he

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- Use the quotient realization of the source and target component projections.
theorem integral_pullback_degree (z : C.evenClass 1) (r : ℝ)
    (h : ∀ x : D.evenClass d, C.integrateEven e T
      (DirectSum.of C.evenClass 1 z * F.pull (DirectSum.of D.evenClass d x)) =
        r * D.integrateEven d U (DirectSum.of D.evenClass d x))
    (a : D.evenCohomologyRing) :
    C.integrateEven e T (DirectSum.of C.evenClass 1 z * F.pull a) =
      r * D.integrateEven d U a := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, mul_zero, map_zero, map_zero, mul_zero]
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, map_add, mul_add]
  | of i x =>
    by_cases he : i = d
    · subst i
      exact h x
    · rw [F.pull_of, C.integrateEven_mul_off T _ _ (by omega),
        D.integrateEven_off U x he, mul_zero]

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- Use the quotient realization of the source and target component projections.
theorem integral_pullback_square (z : C.evenClass 1) (k : D.evenClass 1)
    (h : ∀ (i : ℕ), 1 + i = d → ∀ x : D.evenClass i, C.integrateEven e T
      (DirectSum.of C.evenClass 1 z ^ 2 * F.pull (DirectSum.of D.evenClass i x)) =
        D.integrateEven d U (DirectSum.of D.evenClass 1 k * DirectSum.of D.evenClass i x))
    (a : D.evenCohomologyRing) :
    C.integrateEven e T (DirectSum.of C.evenClass 1 z ^ 2 * F.pull a) =
      D.integrateEven d U (DirectSum.of D.evenClass 1 k * a) := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, mul_zero, mul_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, mul_add, map_add]
  | of i x =>
    by_cases he : 1 + i = d
    · exact h i he x
    · rw [F.pull_of, C.integrateEven_square_off T _ _ (by omega),
        D.integrateEven_mul_off U _ _ he]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.LocalMap
