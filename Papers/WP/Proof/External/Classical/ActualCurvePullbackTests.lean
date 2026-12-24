import Papers.WP.Proof.External.Classical.ActualRealChartAlgebraMap
import Papers.WP.Proof.External.Classical.ActualOffDegreeProductIntegral

/-! Degree tests for the relative dimension one formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped DirectSum
namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I J A B : Type} {d e : ℕ}
  {C : OpenSmoothChartArrows I A (RealChartPoint (2 * e))}
  {D : OpenSmoothChartArrows J B (RealChartPoint (2 * d))}
  (F : OpenSmoothChartMap C D)
  (T : C.evenClass e →ₗ[ℝ] ℝ) (U : D.evenClass d →ₗ[ℝ] ℝ)
  (hd : e = d + 1)

include hd

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- Use the quotient realization of the source and target component projections.
theorem integral_pullback_zero (a : D.evenCohomologyRing) :
    C.integrateEven e T (F.evenAlgebraPullback a) = 0 := by
  change C.integrateEven e T (F.evenRingPullback a) = 0
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | of i x =>
    rw [F.evenRingPullback_of]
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
      (DirectSum.of C.evenClass 1 z * F.evenRingPullback (DirectSum.of D.evenClass d x)) =
        r * D.integrateEven d U (DirectSum.of D.evenClass d x))
    (a : D.evenCohomologyRing) :
    C.integrateEven e T (DirectSum.of C.evenClass 1 z * F.evenRingPullback a) =
      r * D.integrateEven d U a := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, mul_zero, map_zero, map_zero, mul_zero]
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, map_add, mul_add]
  | of i x =>
    by_cases he : i = d
    · subst i
      exact h x
    · rw [F.evenRingPullback_of, C.integrateEven_mul_off T _ _ (by omega),
        D.integrateEven_off U x he, mul_zero]

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- Use the quotient realization of the source and target component projections.
theorem integral_pullback_square (z : C.evenClass 1) (k : D.evenClass 1)
    (h : ∀ (i : ℕ), 1 + i = d → ∀ x : D.evenClass i, C.integrateEven e T
      (DirectSum.of C.evenClass 1 z ^ 2 * F.evenRingPullback (DirectSum.of D.evenClass i x)) =
        D.integrateEven d U (DirectSum.of D.evenClass 1 k * DirectSum.of D.evenClass i x))
    (a : D.evenCohomologyRing) :
    C.integrateEven e T (DirectSum.of C.evenClass 1 z ^ 2 * F.evenRingPullback a) =
      D.integrateEven d U (DirectSum.of D.evenClass 1 k * a) := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, mul_zero, mul_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, mul_add, map_add]
  | of i x =>
    by_cases he : 1 + i = d
    · exact h i he x
    · rw [F.evenRingPullback_of, C.integrateEven_square_off T _ _ (by omega),
        D.integrateEven_mul_off U _ _ he]

end WP.Geometry.Cohomology.OpenSmoothChartMap
