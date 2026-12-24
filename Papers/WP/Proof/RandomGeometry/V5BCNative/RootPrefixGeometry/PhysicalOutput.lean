import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.Support

/-! Actual retained-root/full-prefix sample to physical measured balls.
The finite forest is the ORIGINAL retained array, not a resampled decoder.
All angular-cell hypotheses are supplied on the original finite law by
Support; no desired coupling/ball/limit law is an interface field. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace WP.V5.Brownian.BC.RootPrefixGeometry
open MeasureTheory Common VertexRoot FirstCut StarFactor RootPrefixGluing
open SelectedChildJoint SelectedChildTipExtension ResidualChildPrefixKernel StarPrefixCarrier
open StarPrefixCutoff DecorationPath
open WP.V5.Brownian.BC.Geometry

private theorem actual_good_prefix_negative_label_measured_balls_for_length
    (F : ClassicalFiniteGeometrySource) (n h : ℕ) (p : CodeJoined) (C : CompleteDecoration)
    (hC : p.2.1=Sum.inr C) (hs : forestLeafCount p.1.1.2=n)
    (hchild : unmarkedTag p.1.2=selectedChildTag (jointCode n p.1.1.2))
    (hgood : p∉originalMismatch n h) (hsupp : ForestCellSupport p.1.1.2)
    (k : ℕ) (hk : k<h) (r : ℝ) (hr : 0<r)
    (L : ℝ) (hLength : BlobPatchCell C.1 C.2.1.1 →
      decorationRouteLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩ ≤ L)
    (hNeg : trajectoryLabel p.2.2.val k < -6*r-2*L)
    (GF : GraftMetricRegularity (finiteGraftedData p.1.1.2))
    (GI : GraftMetricRegularity (infiniteGraftedData (attachSource C p.2.2))) :
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) ≃ᵢ
        ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r),
      e ⟨graftedAreaRoot (finiteGraftedData p.1.1.2) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI,by
          simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      MeasurePreserving e ((graftedArea (finiteGraftedData p.1.1.2) GF).comap
        (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) →
          GraftedSurface (finiteGraftedData p.1.1.2) GF))
        ((graftedArea (infiniteGraftedData (attachSource C p.2.2)) GI).comap
          (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r) →
            GraftedSurface (infiniteGraftedData (attachSource C p.2.2)) GI)) := by
  obtain ⟨q,_,_,hrestore,_,_,T,hT,_⟩ := actual_good_prefix_representation n h p C hC hs hchild hgood
  let d := attachSource C p.2.2
  let t := forgetTip q
  have hsupport : ForestCellSupport (finiteSeed d t) := hrestore.symm ▸ hsupp
  obtain ⟨hb,ht,ho⟩ := (actual_finiteSeed_support_iff d t).mp hsupport
  let B : GraftedData → Prop := fun g => ∀ G : GraftMetricRegularity g,
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot g G) r) ≃ᵢ
        ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r),
      e ⟨graftedAreaRoot g G,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData d) GI,by
          simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      MeasurePreserving e ((graftedArea g G).comap
        (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot g G) r) → GraftedSurface g G))
        ((graftedArea (infiniteGraftedData d) GI).comap
          (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData d) GI) r) →
            GraftedSurface (infiniteGraftedData d) GI))
  have hB : B (starData d (finiteChildCode t)) := by
    intro G
    have hL := hLength hb
    have hExact : trajectoryLabel p.2.2.val k <
        -6*r-2*decorationRouteLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩ := by
      linarith only [hL,hNeg]
    exact actual_negative_label_measured_ball_coupling_at_route_length F d hb ho t ht h T hT k hk r hr
      hExact G GI
  have he : finiteGraftedData p.1.1.2=starData d (finiteChildCode t) :=
    (congrArg finiteGraftedData hrestore).symm.trans (starData_finite d t).symm
  have hB' : B (finiteGraftedData p.1.1.2) := he.symm ▸ hB
  exact hB' GF

theorem actual_good_prefix_negative_label_measured_balls_at_route_length
    (F : ClassicalFiniteGeometrySource) (n h : ℕ) (p : CodeJoined) (C : CompleteDecoration)
    (hC : p.2.1=Sum.inr C) (hs : forestLeafCount p.1.1.2=n)
    (hchild : unmarkedTag p.1.2=selectedChildTag (jointCode n p.1.1.2))
    (hgood : p∉originalMismatch n h) (hsupp : ForestCellSupport p.1.1.2)
    (k : ℕ) (hk : k<h) (r : ℝ) (hr : 0<r)
    (hNeg : trajectoryLabel p.2.2.val k <
      -6*r-2*decorationRouteLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩)
    (GF : GraftMetricRegularity (finiteGraftedData p.1.1.2))
    (GI : GraftMetricRegularity (infiniteGraftedData (attachSource C p.2.2))) :
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) ≃ᵢ
        ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r),
      e ⟨graftedAreaRoot (finiteGraftedData p.1.1.2) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI,by
          simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      MeasurePreserving e ((graftedArea (finiteGraftedData p.1.1.2) GF).comap
        (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) →
          GraftedSurface (finiteGraftedData p.1.1.2) GF))
        ((graftedArea (infiniteGraftedData (attachSource C p.2.2)) GI).comap
          (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r) →
            GraftedSurface (infiniteGraftedData (attachSource C p.2.2)) GI)) :=
  actual_good_prefix_negative_label_measured_balls_for_length F n h p C hC hs hchild hgood hsupp
    k hk r hr _ (fun _ => le_rfl) hNeg GF GI

theorem actual_good_prefix_negative_label_measured_balls
    (F : ClassicalFiniteGeometrySource) (n h : ℕ) (p : CodeJoined) (C : CompleteDecoration)
    (hC : p.2.1=Sum.inr C) (hs : forestLeafCount p.1.1.2=n)
    (hchild : unmarkedTag p.1.2=selectedChildTag (jointCode n p.1.1.2))
    (hgood : p∉originalMismatch n h) (hsupp : ForestCellSupport p.1.1.2)
    (k : ℕ) (hk : k<h) (r : ℝ) (hr : 0<r)
    (hNeg : trajectoryLabel p.2.2.val k <
      -6*r-2*cutLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩)
    (GF : GraftMetricRegularity (finiteGraftedData p.1.1.2))
    (GI : GraftMetricRegularity (infiniteGraftedData (attachSource C p.2.2))) :
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) ≃ᵢ
        ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r),
      e ⟨graftedAreaRoot (finiteGraftedData p.1.1.2) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI,by
          simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      MeasurePreserving e ((graftedArea (finiteGraftedData p.1.1.2) GF).comap
        (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) →
          GraftedSurface (finiteGraftedData p.1.1.2) GF))
        ((graftedArea (infiniteGraftedData (attachSource C p.2.2)) GI).comap
          (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r) →
            GraftedSurface (infiniteGraftedData (attachSource C p.2.2)) GI)) :=
  actual_good_prefix_negative_label_measured_balls_for_length F n h p C hC hs hchild hgood hsupp
    k hk r hr _
    (fun hb => (actual_decorationRouteLength_bounds C.1 C.2.1.1 C.2.1.2 hb.2.2 C.2.2.1).2)
    hNeg GF GI

end WP.V5.Brownian.BC.RootPrefixGeometry
