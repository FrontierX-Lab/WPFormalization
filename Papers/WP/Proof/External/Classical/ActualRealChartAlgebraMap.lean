import Papers.WP.Proof.External.Classical.ActualGradedChartPullback

/-! Pullback as a real algebra map. A form pulled from the smaller base
has zero fundamental pairing on a curve family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped DirectSum
namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I J A B : Type} {d e : ℕ}
  {C : OpenSmoothChartArrows I A (Fin d → ℝ)}
  {D : OpenSmoothChartArrows J B (Fin e → ℝ)} (F : OpenSmoothChartMap C D)

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
theorem evenRingPullback_smul (r : ℝ) (z : D.evenCohomologyRing) :
    F.evenRingPullback (r • z) = r • F.evenRingPullback z := by
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : ∀ i, Module ℝ (C.evenClass i) := fun i =>
    inferInstanceAs (Module ℝ (C.closedFormQuotient (2 * i)))
  let _ : ∀ i, AddCommMonoid (D.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (D.closedFormQuotient (2 * i)))
  let _ : ∀ i, Module ℝ (D.evenClass i) := fun i =>
    inferInstanceAs (Module ℝ (D.closedFormQuotient (2 * i)))
  induction z using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | of i a =>
    have h (b : D.evenClass i) :
        r • DirectSum.of D.evenClass i b = DirectSum.of D.evenClass i (r • b) :=
      (map_smul (DirectSum.lof ℝ ℕ D.evenClass i) r b).symm
    rw [h, F.evenRingPullback_of, F.evenRingPullback_of, map_smul (F.pullbackQuotient _)]
    exact map_smul (DirectSum.lof ℝ ℕ C.evenClass i) _ _

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
def evenAlgebraPullback : D.evenCohomologyRing →ₐ[ℝ] C.evenCohomologyRing where
  toRingHom := F.evenRingPullback
  commutes' r := by
    change F.evenRingPullback (algebraMap ℝ D.evenCohomologyRing r) =
      algebraMap ℝ C.evenCohomologyRing r
    rw [Algebra.algebraMap_eq_smul_one, F.evenRingPullback_smul, map_one,
      Algebra.algebraMap_eq_smul_one]

end WP.Geometry.Cohomology.OpenSmoothChartMap
