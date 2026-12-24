import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothNativeBalls.Coupling

/-! Exact SAME smooth measured ball restriction, including radius zero.
No geodesic/null-sphere/normalization hypothesis and no new error event. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace WP.V5.Brownian.BC.SmoothSubscale
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry SmoothNativeBalls
open Common VertexRoot RootPrefixGluing RootPrefixGeometry GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry

lemma nativeSmoothBallRelation_mono (C : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) (x : OrbitSurface Γ) (y : OrbitSurface Δ)
    (r s : ℝ≥0) (hrs : r ≤ s)
    (h : NativeSmoothBallRelation C Γ Δ x y s) : NativeSmoothBallRelation C Γ Δ x y r := by
  obtain ⟨e,he,hm,P,hsrc,htgt,hon,hdist,hsm⟩ := h
  obtain ⟨er,her,herm,honr⟩ := larger_ball_restrict_same_isometry
    (quotientPointedAt C Γ x).toPointedMeasured (quotientPointedAt C Δ y).toPointedMeasured
    r s hrs e he hm
  refine ⟨er,her,herm,P,?_,?_,?_,hdist,hsm⟩
  · intro z
    exact hsrc ⟨z.val,z.property.trans (show (r : ℝ) ≤ s from hrs)⟩
  · intro z
    exact htgt ⟨z.val,z.property.trans (show (r : ℝ) ≤ s from hrs)⟩
  · intro z
    exact (hon ⟨z.val,z.property.trans (show (r : ℝ) ≤ s from hrs)⟩).trans (honr z).symm

lemma smoothPhysicalSuccess_mono (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (r s : ℝ≥0) (hrs : r ≤ s) (p : CodeJoined)
    (h : SmoothPhysicalSuccess C F s p) : SmoothPhysicalSuccess C F r p := by
  obtain ⟨hq,d,hd,RI,hnc,ha,hrel⟩ := h
  exact ⟨hq,d,hd,RI,hnc,ha,nativeSmoothBallRelation_mono C _ _ _ _ r s hrs hrel⟩

end WP.V5.Brownian.BC.SmoothSubscale
