import Papers.WP.Proof.Geometry.CompactBallRestriction.Inward

/-! Actual two-sided ball Hausdorff control in the original common metric.
Only the LIMIT side is geodesic; both balls keep ambient restricted metrics. -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace WP.V5.MeasuredGeometry.CompactBallRestriction

theorem root_closedBall_images_hausdorff_le (X Y : CompactPointedMeasured)
    (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m)
    (hgeo : RootGeodesic Y.toPointedMeasured) (r δ : ℝ) (hδ : 0 < δ) (hr : 2*δ ≤ r)
    (hroot : letI := m; dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) ≤ δ)
    (hH : letI := m; hausdorffDist (range (Sum.inl : X → X ⊕ Y))
      (range (Sum.inr : Y → X ⊕ Y)) < δ) :
    letI := m
    hausdorffDist ((Sum.inl : X → X ⊕ Y) '' closedBall X.root r)
      ((Sum.inr : Y → X ⊕ Y) '' closedBall Y.root r) ≤ 3*δ := by
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨iX,iY⟩ := hm
  have cX : IsCompact (range (Sum.inl : X → X ⊕ Y)) := by
    simpa only [image_univ] using isCompact_univ.image iX.continuous
  have cY : IsCompact (range (Sum.inr : Y → X ⊕ Y)) := by
    simpa only [image_univ] using isCompact_univ.image iY.continuous
  have hfin : hausdorffEDist (range (Sum.inl : X → X ⊕ Y))
      (range (Sum.inr : Y → X ⊕ Y)) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨_,X.root,rfl⟩ ⟨_,Y.root,rfl⟩ cX.isBounded cY.isBounded
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨x,hx,rfl⟩
    have hxWhole : (Sum.inl x : X ⊕ Y) ∈ range (Sum.inl : X → X ⊕ Y) := ⟨x,rfl⟩
    obtain ⟨_,⟨y,rfl⟩,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hxWhole hH hfin
    have hyRoot : dist y Y.root ≤ r+2*δ := by
      have h1 := dist_triangle (Sum.inr y : X ⊕ Y) (Sum.inl x) (Sum.inr Y.root)
      have h2 := dist_triangle (Sum.inl x : X ⊕ Y) (Sum.inl X.root) (Sum.inr Y.root)
      rw [iY.dist_eq] at h1
      rw [iX.dist_eq] at h2
      change dist x X.root ≤ r at hx
      rw [dist_comm (Sum.inr y)] at h1
      linarith
    obtain ⟨y',hy',hyy'⟩ := root_geodesic_inward_point Y.toPointedMeasured hgeo y r (by linarith)
    have hshort : dist y y' ≤ 2*δ := hyy'.trans (max_le (by linarith) (by linarith))
    refine ⟨Sum.inr y',⟨y',hy',rfl⟩,?_⟩
    have ht := dist_triangle (Sum.inl x : X ⊕ Y) (Sum.inr y) (Sum.inr y')
    rw [iY.dist_eq] at ht
    linarith
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨y',hy',hyy'⟩ := root_geodesic_inward_point Y.toPointedMeasured hgeo y (r-2*δ) (by linarith)
    have hshort : dist y y' ≤ 2*δ := by
      change dist y Y.root ≤ r at hy
      exact hyy'.trans (max_le (by linarith) (by linarith))
    have hyWhole : (Sum.inr y' : X ⊕ Y) ∈ range (Sum.inr : Y → X ⊕ Y) := ⟨y',rfl⟩
    obtain ⟨_,⟨x,rfl⟩,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hyWhole hH hfin
    have hx : dist x X.root ≤ r := by
      have h1 := dist_triangle (Sum.inl x : X ⊕ Y) (Sum.inr y') (Sum.inl X.root)
      have h2 := dist_triangle (Sum.inr y' : X ⊕ Y) (Sum.inr Y.root) (Sum.inl X.root)
      rw [iX.dist_eq] at h1
      rw [iY.dist_eq,dist_comm (Sum.inr Y.root)] at h2
      linarith
    refine ⟨Sum.inl x,⟨x,hx,rfl⟩,?_⟩
    have ht := dist_triangle (Sum.inr y : X ⊕ Y) (Sum.inr y') (Sum.inl x)
    rw [iY.dist_eq,dist_comm (Sum.inr y')] at ht
    linarith

end WP.V5.MeasuredGeometry.CompactBallRestriction
