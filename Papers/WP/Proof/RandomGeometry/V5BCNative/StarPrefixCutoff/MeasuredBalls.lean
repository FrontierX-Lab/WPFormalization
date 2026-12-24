import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCutoff.FiniteBarrier

/-! OWN deterministic appSa consumer: a sufficiently negative ACTUAL
source spine label before the matched full-prefix endpoint supplies BOTH
physical barriers, hence the actual measured ambient closed-ball isometry.
No barrier/coupling/law conclusion is a source field or hypothesis. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace WP.V5.Brownian.BC.StarPrefixCutoff
open MeasureTheory Common VertexRoot FirstCut HeadBlob StarPrefixCarrier PairedSideHeight
open DecorationPath GraftCommonArea
open WP.V5.Brownian.BC.Geometry

theorem actual_negative_label_measured_ball_coupling_at_route_length
    (F : ClassicalFiniteGeometrySource) (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (t : FiniteTree) (hT : StrictAdmissible (Real.pi/2) t.1 t.2)
    (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)
    (k : ℕ) (hk : k<h) (r : ℝ) (hr : 0<r)
    (hNeg : trajectoryLabel d.2.2.2.2.val k <
      -6*r-2*decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,d.2.2.1)⟩)
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) :
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) ≃ᵢ ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r),
      e ⟨graftedAreaRoot (starData d (finiteChildCode t)) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData d) GI,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      MeasurePreserving e ((graftedArea (starData d (finiteChildCode t)) GF).comap (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) → GraftedSurface (starData d (finiteChildCode t)) GF))
        ((graftedArea (infiniteGraftedData d) GI).comap (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r) → GraftedSurface (infiniteGraftedData d) GI)) := by
  let w := halfSpineGeometry d.2.2.2.2
  let a := spinePath w k
  obtain ⟨U,hU⟩ := actual_prefix_tree_truncate k h w.val T hk.le
  have hshort : decode t.1 t.2=graftPrefix k (takePrefix k w.val) U := ht.trans hU
  let vf := observedRealSpineVertex w t h T ht k hk
  let vi : RealChildVertex (.inr w) := ⟨spineVertex w k,by intro he;cases he⟩
  have hcF : (starData d (finiteChildCode t)).children d.2.2.1=finiteChildCode t := childrenFamily_active d _
  have hcI : (infiniteGraftedData d).children d.2.2.1=infiniteChildCode d.2.2.2.2 := childrenFamily_active d _
  let vF : RealChildVertex ((starData d (finiteChildCode t)).children d.2.2.1) := hcF.symm ▸ vf
  let vI : RealChildVertex ((infiniteGraftedData d).children d.2.2.1) := hcI.symm ▸ vi
  have haF : vF.val.val=some a :=
    (child_cast_address (starData d (finiteChildCode t)) _ _ hcF vf).trans (actual_observedReal_address w t h T ht k hk)
  have haI : vI.val.val=some a := child_cast_address (infiniteGraftedData d) _ _ hcI vi
  have hLF : incomingLabel ((starData d (finiteChildCode t)).children d.2.2.1) vF.val=trajectoryLabel d.2.2.2.2.val k :=
    (child_cast_label (starData d (finiteChildCode t)) _ _ hcF vf).trans (actual_observedReal_label w t h T ht k hk)
  have hLI : incomingLabel ((infiniteGraftedData d).children d.2.2.1) vI.val=trajectoryLabel d.2.2.2.2.val k :=
    (child_cast_label (infiniteGraftedData d) _ _ hcI vi).trans (actual_spineVertex_label w k)
  have hF (y : GraftRawPoint (starData d (finiteChildCode t))) (hy : ActiveBelow d (finiteChildCode t) a y.1) :
      3*r<dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF y) := by
    have hp := (actual_activeBelow_iff_portBelow d (finiteChildCode t) a y.1).mp hy
    have hp' : PortBelow (starData d (finiteChildCode t)) d.2.2.1 (vF.val.val.getD []) y.1 := by
      rw [haF,Option.getD_some]
      exact hp
    have hh := actual_finite_star_child_barrier_at_route_length F d hb ho t hT GF d.2.2.1 vF y hp'
    rw [hLF] at hh
    have hlt : 3*r < -decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,d.2.2.1)⟩-
        trajectoryLabel d.2.2.2.2.val k/2 := by linarith
    exact hlt.trans_le ((le_max_right 0 _).trans hh)
  have hI (y : GraftRawPoint (infiniteGraftedData d))
      (hy : ActiveBelow d (infiniteChildCode d.2.2.2.2) a y.1) :
      3*r<dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI y) := by
    have hp := (actual_activeBelow_iff_portBelow d (infiniteChildCode d.2.2.2.2) a y.1).mp hy
    have hp' : PortBelow (infiniteGraftedData d) d.2.2.1 (vI.val.val.getD []) y.1 := by
      rw [haI,Option.getD_some]
      exact hp
    exact ReviewedFiniteCoding.actual_infinite_star_child_exclusion_at_route_length F d hb ho GI d.2.2.1 vI y r hr hp'
      (by rw [hLI];exact hNeg)
  exact actual_common_closedBall_rooted_measured_isometry d t k U hshort GF GI r hr hF hI

theorem actual_negative_label_measured_ball_coupling
    (F : ClassicalFiniteGeometrySource) (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (t : FiniteTree) (hT : StrictAdmissible (Real.pi/2) t.1 t.2)
    (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)
    (k : ℕ) (hk : k<h) (r : ℝ) (hr : 0<r)
    (hNeg : trajectoryLabel d.2.2.2.2.val k <
      -6*r-2*cutLength ⟨d.1,(d.2.1.1,d.2.1.2,d.2.2.1)⟩)
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) :
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) ≃ᵢ ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r),
      e ⟨graftedAreaRoot (starData d (finiteChildCode t)) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData d) GI,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      MeasurePreserving e ((graftedArea (starData d (finiteChildCode t)) GF).comap (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (starData d (finiteChildCode t)) GF) r) → GraftedSurface (starData d (finiteChildCode t)) GF))
        ((graftedArea (infiniteGraftedData d) GI).comap (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r) → GraftedSurface (infiniteGraftedData d) GI)) := by
  have hLength := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hb.2.2 d.2.2.1).2
  exact actual_negative_label_measured_ball_coupling_at_route_length F d hb ho t hT h T ht k hk r hr
    (by linarith only [hNeg,hLength]) GF GI


end WP.V5.Brownian.BC.StarPrefixCutoff
