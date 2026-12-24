import Papers.WP.Proof.AlgebraicGeometry.ActualOrbifoldChernPairing

/-! Top powers in the actual quotient algebra are represented by
the iterated exterior product, with the original chart integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open scoped DirectSum
namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A : Type} {d : ℕ} (C : OpenSmoothChartArrows ι A (RealChartPoint d))

def symplecticPower (w : C.closedForms 2) : (n : ℕ) → C.closedForms (2 * n)
  | 0 => C.closedWedgeUnit
  | k + 1 => C.closedWedge (2 * k) 2 (symplecticPower w k) w

set_option synthInstance.maxHeartbeats 160000 in
-- The instance search compares closed forms with their degree-wise quotients.
set_option maxHeartbeats 1400000 in
-- Compare the quotient ring on the total algebra with the graded multiplication.
theorem class_pow (w : C.closedForms 2) (k : ℕ) :
    C.evenCohomologyClass 1 w ^ k = C.evenCohomologyClass k (C.symplecticPower w k) := by
  let _ : ∀ k, AddCommMonoid (C.evenClass k) := fun k =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * k)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := (C.evenClassGCommRing).toGCommSemiring
  induction k with
  | zero =>
    rw [pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, ih]
    unfold evenCohomologyClass
    rw [DirectSum.of_mul_of]
    rfl

set_option synthInstance.maxHeartbeats 160000 in
-- The instance search compares closed forms with their degree-wise quotients.
set_option maxHeartbeats 1000000 in
-- The direct-sum projection compares the two presentations of the real module.
theorem class_pow_integral {k : ℕ} (I : C.evenClass k →ₗ[ℝ] ℝ) (w : C.closedForms 2) :
    C.integrateEven k I (C.evenCohomologyClass 1 w ^ k) =
      I ((C.exactForms (2 * k)).mkQ (C.symplecticPower w k)) := by
  rw [C.class_pow]
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : ∀ i, Module ℝ (C.evenClass i) := fun i =>
    inferInstanceAs (Module ℝ (C.closedFormQuotient (2 * i)))
  change I (DirectSum.component ℝ ℕ C.evenClass k
    (DirectSum.lof ℝ ℕ C.evenClass k ((C.exactForms (2 * k)).mkQ (C.symplecticPower w k)))) = _
  rw [DirectSum.component.of, dite_eq_left rfl]

end WP.Geometry.Cohomology.OpenSmoothChartArrows
