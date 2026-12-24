import Papers.WP.Proof.External.Classical.ActualGradedChartPullback
import Papers.WP.Proof.External.Classical.ActualOrientedChartPermutation

/-! A permutation of charts preserving weights, orientation and stabilizer orders
preserves the weighted fundamental pairing on arbitrary inhomogeneous classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped DirectSum
namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I A : Type} [Fintype I] {n : ℕ}
    {C : OpenSmoothChartArrows I A (RealChartPoint (2 * n))}
    (F : OpenSmoothChartMap C C) (P : OpenAtlasIntegralCutoff C)
    (G : I → Type) [∀ i, Fintype (G i)]
    (hS : C.exactForms (2 * n) ≤
      LinearMap.ker ((P.topIntegral G).comp (C.closedForms (2 * n)).subtype))

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
theorem topQuotient_relabel (h : F.OrientedChartPermutation P G) (z : C.evenClass n) :
    P.cohomologyTopIntegral G hS (F.pullbackQuotient (2 * n) z) =
      P.cohomologyTopIntegral G hS z := by
  refine Submodule.Quotient.induction_on (C.exactForms (2 * n)) z ?_
  intro α
  exact F.topIntegral_relabel P G h α.val

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
theorem integral_relabel (h : F.OrientedChartPermutation P G) (z : C.evenCohomologyRing) :
    C.integrateEven n (P.cohomologyTopIntegral G hS) (F.evenRingPullback z) =
      C.integrateEven n (P.cohomologyTopIntegral G hS) z := by
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : ∀ i, Module ℝ (C.evenClass i) := fun i =>
    inferInstanceAs (Module ℝ (C.closedFormQuotient (2 * i)))
  let T := P.cohomologyTopIntegral G hS
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
  | of i a =>
    rw [F.evenRingPullback_of]
    change T (DirectSum.component ℝ ℕ C.evenClass n
      (DirectSum.lof ℝ ℕ C.evenClass i (F.pullbackQuotient (2 * i) a))) =
      T (DirectSum.component ℝ ℕ C.evenClass n (DirectSum.lof ℝ ℕ C.evenClass i a))
    rw [DirectSum.component.of, DirectSum.component.of]
    by_cases he : i = n
    · subst i
      rw [dite_eq_left rfl, dite_eq_left rfl]
      exact F.topQuotient_relabel P G hS h a
    · rw [dite_eq_right he, dite_eq_right he]

end WP.Geometry.Cohomology.OpenSmoothChartMap
