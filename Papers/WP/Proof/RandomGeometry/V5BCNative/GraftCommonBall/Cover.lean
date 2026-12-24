import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftCommonBall.Distance

/-! Every point of either ACTUAL ambient closed ball has a representative
in the literal common region. This is a quotient argument, not a new law. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace WP.V5.Brownian.BC.GraftCommonBall
open Common VertexRoot FirstCut StarPrefixCarrier StarPrefixGluing
open WP.V5.Brownian.BC.Geometry

lemma graftProjection_surjective (g : GraftedData) (G : GraftMetricRegularity g) :
    Function.Surjective (graftProjection g G) := by
  let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
  exact SeparationQuotient.surjective_mk

section Prefix
variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

theorem actual_finite_ball_common_cover
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (r : ℝ) (hr : 0<r)
    (hbar : ∀ z : GraftRawPoint (starData d (finiteChildCode t)),
      ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot _ GF) (graftProjection _ GF z))
    (x : GraftedSurface (starData d (finiteChildCode t)) GF)
    (hx : dist (graftedAreaRoot _ GF) x≤r) :
    ∃ u : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h),
      graftProjection _ GF (rawInclusion _ _ _ u)=x := by
  obtain ⟨z,rfl⟩ := graftProjection_surjective _ GF x
  have hz : ¬ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 := by
    intro hz
    have hb := hbar z hz
    linarith
  let u := (actualCommonRegionEquiv d (finiteChildCode t)
    (spinePath (halfSpineGeometry d.2.2.2.2) h)).symm ⟨z.1,hz⟩
  refine ⟨(u,z.2),?_⟩
  exact congrArg (graftProjection _ GF) (Prod.ext
    (congrArg Subtype.val ((actualCommonRegionEquiv d (finiteChildCode t)
      (spinePath (halfSpineGeometry d.2.2.2.2) h)).apply_symm_apply _)) rfl)

theorem actual_infinite_ball_common_cover
    (GI : GraftMetricRegularity (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hbar : ∀ z : GraftRawPoint (infiniteGraftedData d),
      ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot _ GI) (graftProjection _ GI z))
    (x : GraftedSurface (infiniteGraftedData d) GI)
    (hx : dist (graftedAreaRoot _ GI) x≤r) :
    ∃ u : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h),
      graftProjection _ GI (rawInclusion _ _ _ (rawEquiv d t h T ht u))=x := by
  obtain ⟨z,rfl⟩ := graftProjection_surjective _ GI x
  have hz : ¬ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 := by
    intro hz
    have hb := hbar z hz
    linarith
  let u := (actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2)
    (spinePath (halfSpineGeometry d.2.2.2.2) h)).symm ⟨z.1,hz⟩
  refine ⟨(rawEquiv d t h T ht).symm (u,z.2),?_⟩
  rw [Equiv.apply_symm_apply]
  exact congrArg (graftProjection _ GI) (Prod.ext
    (congrArg Subtype.val ((actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2)
      (spinePath (halfSpineGeometry d.2.2.2.2) h)).apply_symm_apply _)) rfl)

end Prefix
end WP.V5.Brownian.BC.GraftCommonBall
