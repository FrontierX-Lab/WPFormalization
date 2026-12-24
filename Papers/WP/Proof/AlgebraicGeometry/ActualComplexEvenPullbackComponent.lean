import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEvenPullback

/-! Commutation of pullback with projection to a homogeneous summand. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped DirectSum
namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I J A B : Type} {d e : ℕ}
  {C : OpenSmoothChartArrows I A (Fin d → ℝ)}
  {D : OpenSmoothChartArrows J B (Fin e → ℝ)}
  (F : OpenSmoothChartMap C D)

set_option maxHeartbeats 1200000 in
-- The graded components reduce both real linear maps to additive homomorphisms.
set_option synthInstance.maxHeartbeats 120000 in
-- The graded projection is linear on the direct sum of quotient spaces.
theorem pullbackEven_component (i : ℕ) (x : D.evenCohomologyRing) :
    DirectSum.component ℝ ℕ C.evenClass i (F.pullbackEven x) =
      F.pullbackQuotient (2 * i) (DirectSum.component ℝ ℕ D.evenClass i x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | of j a =>
    rw [F.pullbackEven_of]
    change DirectSum.component ℝ ℕ C.evenClass i
      (DirectSum.lof ℝ ℕ C.evenClass j (F.pullbackQuotient (2 * j) a)) =
      F.pullbackQuotient (2 * i)
        (DirectSum.component ℝ ℕ D.evenClass i (DirectSum.lof ℝ ℕ D.evenClass j a))
    rw [DirectSum.component.of, DirectSum.component.of]
    by_cases h : j = i
    · subst j
      rw [dite_eq_left rfl, dite_eq_left rfl]
    rw [dite_eq_right h, dite_eq_right h, map_zero]

end WP.Geometry.Cohomology.OpenSmoothChartMap
