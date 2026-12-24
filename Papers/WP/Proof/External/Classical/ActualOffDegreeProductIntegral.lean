import Papers.WP.Proof.External.Classical.ActualGradedChartPullback

/-! Top-component support in the actual direct sum of even classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped DirectSum
namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {I A : Type} {d m : ℕ} (C : OpenSmoothChartArrows I A (Fin d → ℝ))
    (T : C.evenClass m →ₗ[ℝ] ℝ)

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
theorem integrateEven_off {i : ℕ} (a : C.evenClass i) (h : i ≠ m) :
    C.integrateEven m T (DirectSum.of C.evenClass i a) = 0 := by
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : ∀ i, Module ℝ (C.evenClass i) := fun i =>
    inferInstanceAs (Module ℝ (C.closedFormQuotient (2 * i)))
  change T (DirectSum.component ℝ ℕ C.evenClass m (DirectSum.lof ℝ ℕ C.evenClass i a)) = 0
  rw [DirectSum.component.of, dite_eq_right h, map_zero]

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
theorem integrateEven_mul_off {i j : ℕ} (a : C.evenClass i) (b : C.evenClass j)
    (h : i + j ≠ m) :
    C.integrateEven m T (DirectSum.of C.evenClass i a * DirectSum.of C.evenClass j b) = 0 := by
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := (C.evenClassGCommRing).toGCommSemiring
  rw [DirectSum.of_mul_of]
  exact C.integrateEven_off T _ h

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
theorem integrateEven_square_off {j : ℕ} (a : C.evenClass 1) (b : C.evenClass j)
    (h : 2 + j ≠ m) :
    C.integrateEven m T
      (DirectSum.of C.evenClass 1 a ^ 2 * DirectSum.of C.evenClass j b) = 0 := by
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := (C.evenClassGCommRing).toGCommSemiring
  rw [sq, DirectSum.of_mul_of]
  exact C.integrateEven_mul_off T _ _ h

end WP.Geometry.Cohomology.OpenSmoothChartArrows
