import Papers.WP.Proof.Geometry.ActualCuspCoordinate.GreenCoupling
import Papers.WP.Proof.Geometry.ActualCuspCalibration.WeightedExhaustion
import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.ActualEuclidean

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.CuspCoordinate
open WP.V5.Stage1.CuspCalibration WP.V5.Stage1.CuspPartitionArea
open WP.V5.Stage1.PeriodicPartition WP.V5.Stage1.HyperbolicH1
open WP.Geometry.HyperbolicCusps

/-- Exact physical Poincare-area invariance of the actual SL frame. -/
theorem frame_area_preserving (P : SL(2,ℝ)) :
    MeasurePreserving (fun z : ℍ => P • z) volume volume :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume

/-- The intrinsic divergence integral in the actual frame equals the
normalized one. The source carrier and area measure are unchanged. -/
theorem frame_divergence_integral (P : SL(2,ℝ)) (W : Set ℍ) (R : ℝ) :
    (∫ z in (fun v : ℍ => P • v) ⁻¹' W,
      periodicCuspTest R (z : ℂ) - z.im * fderiv ℝ (periodicCuspTest R) (z : ℂ) Complex.I) =
      ∫ z in W, periodicCuspTest R ((P⁻¹ • z : ℍ) : ℂ) -
        (P⁻¹ • z : ℍ).im * fderiv ℝ (periodicCuspTest R) ((P⁻¹ • z : ℍ) : ℂ) Complex.I := by
  have hm := (frame_area_preserving P).restrict_preimage_emb (Homeomorph.smul P).measurableEmbedding W
  have h := hm.integral_comp (Homeomorph.smul P).measurableEmbedding
    (fun z : ℍ => periodicCuspTest R ((P⁻¹ • z : ℍ) : ℂ) -
      (P⁻¹ • z : ℍ).im * fderiv ℝ (periodicCuspTest R) ((P⁻¹ • z : ℍ) : ℂ) Complex.I)
  simpa only [inv_smul_smul] using h

/-- The SAME actual frame preserves normalized H1 and frontier. The
normalized period weight is exactly the previously constructed cuspWeight. -/
theorem frame_boundary_partition (P : SL(2,ℝ)) (W : Set ℍ) :
    (∫⁻ z in frontier ((fun v : ℍ => P • v) ⁻¹' W),
      ENNReal.ofReal (periodWeight 1 z.re) ∂(Measure.hausdorffMeasure 1 : Measure ℍ)) =
      ∫⁻ z in frontier W, cuspWeight P z ∂(Measure.hausdorffMeasure 1 : Measure ℍ) := by
  have hm := (IsometryEquiv.constSMul (X := ℍ) P).measurePreserving_hausdorffMeasure 1
  have h := hm.setLIntegral_comp_preimage_emb (Homeomorph.smul P).measurableEmbedding
    (cuspWeight P) (frontier W)
  change (∫⁻ a : ℍ in (Homeomorph.smul P) ⁻¹' frontier W, cuspWeight P (P • a)
    ∂(Measure.hausdorffMeasure 1 : Measure ℍ)) = _ at h
  rw [(Homeomorph.smul P).preimage_frontier] at h
  have he : (⇑(Homeomorph.smul P) : ℍ → ℍ) = (fun v : ℍ => P • v) := rfl
  rw [he] at h
  simpa [cuspWeight, cuspCoordinates, horizontalCoordinates] using h

/-- Compact-local frontier H1 finiteness is transported by an ACTUAL
hyperbolic isometry, then by the proved local coordinate comparison.
No arbitrary homeomorphism is treated as a metric chart. -/
theorem frame_coordinate_frontier_local_finite
    (P : SL(2,ℝ)) (W : Set ℍ)
    (hlocal : ∀ T : Set ℍ, IsCompact T →
      (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier W ∩ T) < ⊤)
    (T : Set ℂ) (hT : IsCompact T) (hpos : T ⊆ {w : ℂ | 0 < w.im}) :
    (Measure.hausdorffMeasure 1 : Measure ℂ)
      (frontier (UpperHalfPlane.coe '' ((fun v : ℍ => P • v) ⁻¹' W)) ∩ T) < ⊤ := by
  let S := (fun v : ℍ => P • v) ⁻¹' W
  have hrange : T ⊆ range UpperHalfPlane.coe := fun w hw => ⟨⟨w,hpos hw⟩,rfl⟩
  have hpre : IsCompact (UpperHalfPlane.coe ⁻¹' T) :=
    UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr (by
      rw [image_preimage_eq_inter_range,inter_eq_self_of_subset_left hrange]
      exact hT)
  have hfin : (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier S ∩ UpperHalfPlane.coe ⁻¹' T) < ⊤ := by
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul P
    have he : e '' (frontier S ∩ UpperHalfPlane.coe ⁻¹' T) =
        frontier W ∩ e '' (UpperHalfPlane.coe ⁻¹' T) := by
      change e '' (frontier (e ⁻¹' W) ∩ UpperHalfPlane.coe ⁻¹' T) = _
      rw [← e.preimage_frontier W]
      exact image_preimage_inter _ _ _
    rw [← (isometry_smul ℍ P).hausdorffMeasure_image (Or.inl zero_le_one)]
    change (Measure.hausdorffMeasure 1 : Measure ℍ) (e '' (frontier S ∩ UpperHalfPlane.coe ⁻¹' T)) < ⊤
    rw [he]
    exact hlocal _ (hpre.image e.continuous)
  rw [coordinate_frontier_inter_positive_compact S T hrange]
  exact coordinateH1_compact_lt_top _ _ hpre hfin

/-- Compact-coordinate GG genuinely bounds the actual framed periodic
bulk integral by the same framed, weighted lifted-frontier H1. -/
theorem framed_periodic_divergence_le_boundary
    (P : SL(2,ℝ)) (W : Set ℍ) (hW : MeasurableSet W)
    (hlocal : ∀ T : Set ℍ, IsCompact T →
      (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier W ∩ T) < ⊤)
    (R : ℝ) (hR : 0 < R) :
    ENNReal.ofReal |∫ z in W, periodicCuspTest R ((P⁻¹ • z : ℍ) : ℂ) -
      (P⁻¹ • z : ℍ).im * fderiv ℝ (periodicCuspTest R) ((P⁻¹ • z : ℍ) : ℂ) Complex.I| ≤
      ∫⁻ z in frontier W, cuspWeight P z ∂(Measure.hausdorffMeasure 1 : Measure ℍ) := by
  have h := normalized_periodic_divergence_le_weighted_boundary
    ((fun v : ℍ => P • v) ⁻¹' W) ((Homeomorph.smul P).measurable hW)
    (fun T hT hpos => (frame_coordinate_frontier_local_finite P W hlocal T hT hpos).ne) R hR
  rwa [frame_divergence_integral P W R, frame_boundary_partition P W] at h

end WP.V5.Stage1.CuspCoordinate
