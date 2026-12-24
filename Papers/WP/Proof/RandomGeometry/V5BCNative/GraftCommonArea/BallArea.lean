import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftCommonArea.CommonArea

/-! The SAME closed-ball isometry preserves the original unrenormalized
triangle-area sum. Only its proved exact on-pieces action is consumed. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace WP.V5.Brownian.BC.GraftCommonArea
open MeasureTheory Set Metric Common VertexRoot FirstCut StarPrefixCarrier StarPrefixGluing GraftCommonBall
open WP.V5.Brownian.BC.Geometry

variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

theorem actual_common_ball_area_preserving
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hF : ∀ z : GraftRawPoint (starData d (finiteChildCode t)), ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF z))
    (hI : ∀ z : GraftRawPoint (infiniteGraftedData d), ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI z))
    (e : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) ≃ᵢ ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r))
    (hon : ∀ (x : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h))
      (hx : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x))≤r),
      e ⟨graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x),by erw [Metric.mem_closedBall,dist_comm];exact hx⟩=
        ⟨graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) x)),by
          erw [Metric.mem_closedBall,dist_comm]
          exact (actual_common_ball_membership d t h T ht GF GI r hr hF hI x).mp hx⟩) :
    MeasurePreserving e ((graftedArea (starData d (finiteChildCode t)) GF).comap (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) → GraftedSurface (starData d (finiteChildCode t)) GF))
      ((graftedArea (infiniteGraftedData d) GI).comap (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r) → GraftedSurface (infiniteGraftedData d) GI)) := by
  refine ⟨e.continuous.measurable,?_⟩
  ext B hB
  let fF := (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) → GraftedSurface (starData d (finiteChildCode t)) GF)
  let fI := (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r) → GraftedSurface (infiniteGraftedData d) GI)
  have hfF : MeasurableEmbedding fF := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hfI : MeasurableEmbedding fI := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  let AF := fF '' (e ⁻¹' B)
  let AI := fI '' B
  have hAF : MeasurableSet AF := hfF.measurableSet_image' (e.continuous.measurable hB)
  have hAI : MeasurableSet AI := hfI.measurableSet_image' hB
  have hAFsub : AF ⊆ Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hAIsub : AI ⊆ Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hEq (x : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
      (fun z : Triangle => graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (x.1,z))) ⁻¹' AF=
        (fun z : Triangle => graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (x.1,z)))) ⁻¹' AI := by
    ext z
    constructor
    · rintro ⟨p,hp,hpval⟩
      dsimp only [fF] at hpval
      have hx : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (x.1,z)))≤r := by
        erw [←hpval]
        simpa only [Metric.mem_closedBall,dist_comm] using p.property
      have he := hon (x.1,z) hx
      have hp' : p=⟨graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (x.1,z)),by erw [Metric.mem_closedBall,dist_comm];exact hx⟩ :=
        Subtype.ext hpval
      refine ⟨e p,hp,?_⟩
      erw [hp',he]
    · rintro ⟨p,hp,hpval⟩
      dsimp only [fI] at hpval
      have hxI : dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (x.1,z))))≤r := by
        erw [←hpval]
        simpa only [Metric.mem_closedBall,dist_comm] using p.property
      have hx := (actual_common_ball_membership d t h T ht GF GI r hr hF hI (x.1,z)).mpr hxI
      let q : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) := ⟨graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (x.1,z)),by erw [Metric.mem_closedBall,dist_comm];exact hx⟩
      have he : e q=p := by
        apply Subtype.ext
        have hh := congrArg Subtype.val (hon (x.1,z) hx)
        exact hh.trans hpval.symm
      refine ⟨q,?_,rfl⟩
      change e q∈B
      erw [he]
      exact hp
  have hFA := congrArg (fun m : Measure (GraftedSurface (starData d (finiteChildCode t)) GF) => m AF)
    (actual_ball_area_common_pieces d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) GF r hr hF)
  have hIA := congrArg (fun m : Measure (GraftedSurface (infiniteGraftedData d) GI) => m AI)
    (actual_ball_area_common_pieces d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) GI r hr hI)
  erw [Measure.restrict_apply hAF,Measure.restrict_apply hAF,inter_eq_left.mpr hAFsub] at hFA
  erw [Measure.restrict_apply hAI,Measure.restrict_apply hAI,inter_eq_left.mpr hAIsub] at hIA
  erw [Measure.map_apply e.continuous.measurable hB,hfF.comap_apply,hfI.comap_apply]
  change graftedArea (starData d (finiteChildCode t)) GF AF=graftedArea (infiniteGraftedData d) GI AI
  erw [hFA,hIA,commonArea,Measure.sum_apply _ hAF,commonArea,Measure.sum_apply _ hAI]
  erw [←(carrierEquiv d t h T ht).tsum_eq
    (fun v => (triangleArea.map (graftPiece (infiniteGraftedData d) GI (embed d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) v))) AI)]
  apply tsum_congr
  intro x
  erw [Measure.map_apply (actual_graftPiece_measurable _ GF _) hAF,
    Measure.map_apply (actual_graftPiece_measurable _ GI _) hAI]
  exact congrArg triangleArea (hEq (x,d.2.1.2.2.2))

end WP.V5.Brownian.BC.GraftCommonArea
