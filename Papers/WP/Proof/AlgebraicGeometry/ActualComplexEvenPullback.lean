import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEvenProductPullback

/-! The pullback on actual even cohomology is a ring homomorphism. -/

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

set_option synthInstance.maxHeartbeats 120000 in
-- The graded ring structure comes from the quotient of closed forms on each diagram.
def pullbackEven : D.evenCohomologyRing →+* C.evenCohomologyRing := by
  let _ : DirectSum.GSemiring D.evenClass := D.evenClassGCommRing.toGRing.toGSemiring
  let z := C.evenClassGCommRing.toGRing.toGSemiring
  let _ := z.toGOne
  let _ := z.toGNonUnitalNonAssocSemiring
  refine DirectSum.toSemiring (A := D.evenClass) (R := C.evenCohomologyRing)
    F.summandPullback ?_ ?_
  · change DirectSum.of C.evenClass 0 (F.pullbackQuotient 0 D.quotientWedgeUnit) = _
    rw [F.pullbackQuotient_wedgeUnit]
    exact (DirectSum.one_def C.evenClass).symm
  intro i j a b
  change DirectSum.of C.evenClass (i + j)
    (F.pullbackQuotient (2 * (i + j)) (GradedMonoid.GMul.mul (A := D.evenClass) a b)) =
      DirectSum.of C.evenClass i (F.pullbackQuotient (2 * i) a) *
        DirectSum.of C.evenClass j (F.pullbackQuotient (2 * j) b)
  rw [DirectSum.of_mul_of, F.product_pullback]

set_option synthInstance.maxHeartbeats 120000 in
-- The additive map uses the same quotient structure on every summand.
theorem pullbackEven_of (i : ℕ) (a : D.evenClass i) :
    F.pullbackEven (DirectSum.of D.evenClass i a) =
      DirectSum.of C.evenClass i (F.pullbackQuotient (2 * i) a) := by
  let _ : DirectSum.GSemiring D.evenClass := D.evenClassGCommRing.toGRing.toGSemiring
  unfold pullbackEven
  rw [DirectSum.toSemiring_of]
  rfl

end WP.Geometry.Cohomology.OpenSmoothChartMap
