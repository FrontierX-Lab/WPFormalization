import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftCommonArea.BallArea

/-! Actual measured ambient closed balls: the single rooted isometry
proved from whole chain metrics preserves the original unrenormalized area.
No probability/law/result field is an input or output. -/
noncomputable section
namespace WP.V5.Brownian.BC.GraftCommonArea
open MeasureTheory Common VertexRoot FirstCut StarPrefixCarrier StarPrefixGluing GraftCommonBall
open WP.V5.Brownian.BC.Geometry

variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

include T ht in
theorem actual_common_closedBall_rooted_measured_isometry
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hF : ∀ z : GraftRawPoint (starData d (finiteChildCode t)), ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF z))
    (hI : ∀ z : GraftRawPoint (infiniteGraftedData d), ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI z)) :
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) ≃ᵢ ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r),
      e ⟨graftedAreaRoot (starData d (finiteChildCode t)) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData d) GI,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      MeasurePreserving e ((graftedArea (starData d (finiteChildCode t)) GF).comap (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) → GraftedSurface (starData d (finiteChildCode t)) GF))
        ((graftedArea (infiniteGraftedData d) GI).comap (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r) → GraftedSurface (infiniteGraftedData d) GI)) := by
  obtain ⟨e,he,hon⟩ := actual_common_closedBall_rooted_isometry_on_pieces d t h T ht GF GI r hr hF hI
  exact ⟨e,he,actual_common_ball_area_preserving d t h T ht GF GI r hr hF hI e hon⟩

end WP.V5.Brownian.BC.GraftCommonArea
