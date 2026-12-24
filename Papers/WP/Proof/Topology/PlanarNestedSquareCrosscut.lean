import Papers.WP.Proof.Topology.PlanarSquareNormalization
import Papers.WP.Proof.Topology.PlanarHorizontalCrosscut

noncomputable section
open Metric Set Schoenflies
open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry

namespace WP.Topology.PlanarNestedSquareCrosscut

lemma jordan_image (F : Plane ≃ₜ Plane) {C : Set Plane} (hC : IsJordanCurve C) :
    IsJordanCurve (F '' C) := by
  obtain ⟨f,hf,rfl⟩ := hC
  refine ⟨F ∘ f, ⟨F.continuous.comp_continuousOn hf.continuousOn, ?_, ?_⟩, ?_⟩
  · simp only [Function.comp_apply, hf.closes]
  · exact F.injective.injOn.comp hf.injOn (mapsTo_univ _ _)
  · rw [Set.image_comp]

lemma nesting_images {f g : ClosedLoop ℂ} (D : DiskBoundedBy f) (E : DiskBoundedBy g)
    (hnest : Set.range D.map ⊆ interior (Set.range E.map)) :
    PlanarDiskRegion.diskImage D ⊆ PlanarDiskRegion.diskInterior E := by
  rintro y ⟨z,hz,rfl⟩
  rw [PlanarDiskRegion.diskInterior, PlanarDiskRegion.diskImage,
    ← PlanarJordanBridge.complexPlaneHomeomorph.image_interior]
  exact ⟨z,hnest hz,rfl⟩

/-- A reduction of the original nested-disk input to a square inner region
and a real polygonal crosscut of the actual outer Jordan domain.
This is preparation for the annulus theorem, not the annulus theorem itself. -/
theorem exists_nested_square_crosscut {f g : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (E : DiskBoundedBy g)
    (hnest : Set.range D.map ⊆ interior (Set.range E.map)) :
    ∃ (F : Plane ≃ₜ Plane) (l r : ℝ),
      F '' PlanarDiskRegion.boundary D = modelCurve ∧
      F '' PlanarDiskRegion.diskImage D = Plane.closedSquare 0 1 ∧
      F '' PlanarDiskRegion.diskInterior D = Plane.openSquare 0 1 ∧
      IsJordanCurve (F '' PlanarDiskRegion.boundary E) ∧
      Plane.closedSquare 0 1 ⊆ inside (F '' PlanarDiskRegion.boundary E) ∧
      l < -1 ∧ 1 < r ∧
      IsCrosscut (F '' PlanarDiskRegion.boundary E)
        (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0) := by
  obtain ⟨F,hbd,hsq,hop⟩ := PlanarSquareNormalization.exists_square_normalization D
  have hC := jordan_image F (PlanarDiskRegion.isJordanCurve_boundary E)
  have hsub : Plane.closedSquare 0 1 ⊆ inside (F '' PlanarDiskRegion.boundary E) := by
    rw [← hsq, ← PlanarSquareNormalization.image_inside,
      ← PlanarDiskRegion.diskInterior_eq_inside]
    exact Set.image_mono (nesting_images D E hnest)
  have hunit : ∀ t ∈ Icc (-1 : ℝ) 1,
      Plane.mk t 0 ∈ inside (F '' PlanarDiskRegion.boundary E) := by
    intro t ht
    apply hsub
    change max |t - 0| |0 - 0| ≤ 1
    simpa only [sub_zero, abs_zero] using max_le (abs_le.mpr ht) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨l,r,hl,hr,hcut⟩ := PlanarHorizontalCrosscut.exists_horizontal_crosscut hC hunit
  exact ⟨F,l,r,hbd,hsq,hop,hC,hsub,hl,hr,hcut⟩

end WP.Topology.PlanarNestedSquareCrosscut
