import Papers.WP.Proof.External.Classical.ActualDisjointCurvatureProducts

/-! Transfer identities of actual lines to the graded even algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Geometry.Cohomology.OpenSmoothChartMap
variable {I J A B : Type} {d e : ℕ}
    {C : OpenSmoothChartArrows I A (RealChartPoint d)}
    {D : OpenSmoothChartArrows J B (RealChartPoint e)} (F : OpenSmoothChartMap C D)
    {L : OpenComplexLineFrames D} {M N : OpenComplexLineFrames C}

set_option synthInstance.maxHeartbeats 160000 in
-- Both sides are represented in degree two of the quotient.
set_option maxHeartbeats 1800000 in
-- The degree-one inclusion in the graded direct sum is additive.
theorem chern_of_pullback_tensor (K : OpenComplexLineConnection D L)
    (E : OpenComplexLineConnection C M) (T : OpenComplexLineConnection C N)
    (Q : OpenComplexLineFrameIso N ((F.pullbackLineFrames L).tensor M)) :
    T.inEvenRing = F.evenRingPullback K.inEvenRing + E.inEvenRing := by
  have ht := Q.firstChernQuotient_eq T ((F.pullbackLineConnection K).tensor E)
  rw [OpenComplexLineConnection.firstChernQuotient_tensor,
    ← F.firstChernQuotient_pullback] at ht
  unfold OpenComplexLineConnection.inEvenRing
  rw [F.evenRingPullback_of, ht, map_add]

end WP.Geometry.Cohomology.OpenSmoothChartMap
