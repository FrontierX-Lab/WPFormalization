import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasChernPullback
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasChernFrameIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOrbifoldChernPairing

/-! Pullback of an actual chart map on the graded even cohomology ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped DirectSum
namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I J A B : Type} {d e : ℕ}
  {C : OpenSmoothChartArrows I A (Fin d → ℝ)}
  {D : OpenSmoothChartArrows J B (Fin e → ℝ)} (F : OpenSmoothChartMap C D)

private def degreeMove {p q : ℕ} (C : OpenSmoothChartArrows I A (Fin d → ℝ))
    (h : p = q) : C.closedFormQuotient p ≃ₗ[ℝ] C.closedFormQuotient q := by
  subst q
  exact LinearEquiv.refl ℝ _

private theorem pullback_degreeMove {p q : ℕ} (h : p = q) (a : D.closedFormQuotient p) :
    F.pullbackQuotient q (degreeMove D h a) = degreeMove C h (F.pullbackQuotient p a) := by
  subst q
  rfl

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
def evenRingPullback : D.evenCohomologyRing →+* C.evenCohomologyRing := by
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := (C.evenClassGCommRing).toGCommSemiring
  let _ : ∀ i, AddCommMonoid (D.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (D.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing D.evenClass := D.evenClassGCommRing
  let _ : DirectSum.GCommSemiring D.evenClass := (D.evenClassGCommRing).toGCommSemiring
  refine DirectSum.toSemiring (A := D.evenClass) (fun i =>
    (DirectSum.of C.evenClass i).comp (F.pullbackQuotient (2 * i)).toAddMonoidHom) ?_ ?_
  · change DirectSum.of C.evenClass 0 (F.pullbackQuotient 0 D.quotientWedgeUnit) = _
    rw [F.pullbackQuotient_wedgeUnit]
    rfl
  · intro i j a b
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, DirectSum.of_mul_of]
    apply congrArg (DirectSum.of C.evenClass (i + j))
    change F.pullbackQuotient (2 * (i + j)) (degreeMove D (Nat.mul_add 2 i j).symm
      (D.quotientWedge (2 * i) (2 * j) a b)) = _
    rw [F.pullback_degreeMove, F.pullbackQuotient_wedge]
    rfl

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
theorem evenRingPullback_of (i : ℕ) (a : D.evenClass i) :
    F.evenRingPullback (DirectSum.of D.evenClass i a) =
      DirectSum.of C.evenClass i (F.pullbackQuotient (2 * i) a) := by
  let _ : ∀ i, AddCommMonoid (D.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (D.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing D.evenClass := D.evenClassGCommRing
  let _ : DirectSum.GCommSemiring D.evenClass := (D.evenClassGCommRing).toGCommSemiring
  unfold evenRingPullback
  rw [DirectSum.toSemiring_of]
  rfl

end WP.Geometry.Cohomology.OpenSmoothChartMap
