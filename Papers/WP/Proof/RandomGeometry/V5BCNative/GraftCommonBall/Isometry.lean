import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftCommonBall.Cover

/-! Rooted isometry of the ACTUAL ambient closed balls, obtained from
whole quotient distances and all-point common-region coverage. No intrinsic
ball metric, normalized area, measurable seed selection or law is asserted. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace WP.V5.Brownian.BC.GraftCommonBall
open Common VertexRoot FirstCut StarPrefixCarrier StarPrefixGluing
open WP.V5.Brownian.BC.Geometry

variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

include T ht in
theorem actual_common_closedBall_rooted_isometry_on_pieces
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hF : ∀ z : GraftRawPoint (starData d (finiteChildCode t)), ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF z))
    (hI : ∀ z : GraftRawPoint (infiniteGraftedData d), ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI z)) :
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) ≃ᵢ
        ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r),
      e ⟨graftedAreaRoot (starData d (finiteChildCode t)) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData d) GI,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      ∀ (x : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h))
        (hx : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x))≤r),
        e ⟨graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x),by rw [Metric.mem_closedBall,dist_comm];exact hx⟩=
          ⟨graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) x)),by
            rw [Metric.mem_closedBall,dist_comm]
            exact (actual_common_ball_membership d t h T ht GF GI r hr hF hI x).mp hx⟩ := by
  classical
  let BF := ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r)
  let BI := ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r)
  have hc (p : BF) : ∃ u : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h),
      graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) u)=p.val :=
    actual_finite_ball_common_cover d t h GF r hr hF p.val
      (by simpa only [Metric.mem_closedBall,dist_comm] using p.property)
  choose u hu using hc
  have hb (p : BF) : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (u p)))≤r := by
    rw [hu]
    simpa only [Metric.mem_closedBall,dist_comm] using p.property
  let f : BF → BI := fun p => ⟨graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (u p))),by
    rw [Metric.mem_closedBall,dist_comm]
    exact (actual_common_ball_membership d t h T ht GF GI r hr hF hI (u p)).mp (hb p)⟩
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    change dist (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (u p)))) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (u q))))=
      dist p.val q.val
    rw [←actual_common_ball_distances d t h T ht GF GI r hr hF hI (u p) (u q) (hb p) (hb q),hu,hu]
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨v,hv⟩ := actual_infinite_ball_common_cover d t h T ht GI r hr hI z.val
      (by simpa only [Metric.mem_closedBall,dist_comm] using z.property)
    have hbI : dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) v)))≤r := by
      rw [hv]
      simpa only [Metric.mem_closedBall,dist_comm] using z.property
    have hbF := (actual_common_ball_membership d t h T ht GF GI r hr hF hI v).mpr hbI
    let p : BF := ⟨graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) v),by rw [Metric.mem_closedBall,dist_comm];exact hbF⟩
    refine ⟨p,Subtype.ext ?_⟩
    change graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (u p)))=z.val
    rw [←hv]
    apply eq_of_dist_eq_zero
    rw [←actual_common_ball_distances d t h T ht GF GI r hr hF hI (u p) v (hb p) hbF,hu]
    exact dist_self _
  let e : BF ≃ᵢ BI := ⟨Equiv.ofBijective f ⟨hi.injective,hs⟩,hi⟩
  refine ⟨e,?_,?_⟩
  · apply Subtype.ext
    let p : BF := ⟨graftedAreaRoot (starData d (finiteChildCode t)) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩
    let o := commonRoot d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)
    have ho : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) o))≤r := by
      change dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftedAreaRoot (starData d (finiteChildCode t)) GF)≤r
      simpa only [dist_self] using hr.le
    change graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (u p)))=graftedAreaRoot (infiniteGraftedData d) GI
    apply eq_of_dist_eq_zero
    change dist (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (u p)))) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) o)))=0
    rw [←actual_common_ball_distances d t h T ht GF GI r hr hF hI (u p) o (hb p) ho,hu]
    exact dist_self _
  · intro x hx
    apply Subtype.ext
    let p : BF := ⟨graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x),by rw [Metric.mem_closedBall,dist_comm];exact hx⟩
    change graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (u p)))=graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) x))
    apply eq_of_dist_eq_zero
    rw [←actual_common_ball_distances d t h T ht GF GI r hr hF hI (u p) x (hb p) hx,hu]
    exact dist_self _

include T ht in
theorem actual_common_closedBall_rooted_isometry
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hF : ∀ z : GraftRawPoint (starData d (finiteChildCode t)), ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF z))
    (hI : ∀ z : GraftRawPoint (infiniteGraftedData d), ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI z)) :
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) ≃ᵢ
        ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r),
      e ⟨graftedAreaRoot (starData d (finiteChildCode t)) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData d) GI,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ := by
  obtain ⟨e,he,_⟩ := actual_common_closedBall_rooted_isometry_on_pieces d t h T ht GF GI r hr hF hI
  exact ⟨e,he⟩

end WP.V5.Brownian.BC.GraftCommonBall
