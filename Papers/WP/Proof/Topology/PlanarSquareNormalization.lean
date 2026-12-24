import Papers.WP.Proof.Topology.PlanarDiskRegion
import Vendor.PlanarJordan.Schoenflies.JordanSchoenflies

noncomputable section
open Metric Set Schoenflies
open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry

namespace WP.Topology.PlanarSquareNormalization

lemma isBounded_image (F : Plane ≃ₜ Plane) {S : Set Plane} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (F '' S) :=
  (hS.isCompact_closure.image F.continuous).isBounded.subset (Set.image_mono subset_closure)

lemma isBounded_image_iff (F : Plane ≃ₜ Plane) (S : Set Plane) :
    Bornology.IsBounded (F '' S) ↔ Bornology.IsBounded S := by
  constructor
  · intro h
    have h' := isBounded_image F.symm h
    simpa only [Set.image_image, F.symm_apply_apply, Set.image_id'] using h'
  · exact isBounded_image F

lemma mem_inside_image_iff (F : Plane ≃ₜ Plane) (C : Set Plane) (x : Plane) :
    F x ∈ inside (F '' C) ↔ x ∈ inside C := by
  by_cases hx : x ∈ C
  · have hFx : F x ∈ F '' C := mem_image_of_mem F hx
    simp only [mem_inside_iff, hx, hFx, not_true_eq_false, false_and]
  · have hFx : F x ∉ F '' C := by simpa only [F.injective.mem_set_image] using hx
    have hcomp := F.image_connectedComponentIn (show x ∈ Cᶜ from hx)
    rw [F.image_compl] at hcomp
    simp only [mem_inside_iff, hx, hFx, not_false_eq_true, true_and]
    rw [← hcomp, isBounded_image_iff]

/-- Plane homeomorphisms preserve the bounded complementary regions of every set. -/
lemma image_inside (F : Plane ≃ₜ Plane) (C : Set Plane) :
    F '' inside C = inside (F '' C) := by
  ext y
  obtain ⟨x,rfl⟩ := F.surjective y
  rw [F.injective.mem_set_image, mem_inside_image_iff]

/-- An actual disk from the original project admits an ambient square
normalization, simultaneously identifying its boundary, closed region, and
interior with the corresponding actual square sets. -/
theorem exists_square_normalization {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    ∃ F : Plane ≃ₜ Plane,
      F '' PlanarDiskRegion.boundary D = modelCurve ∧
      F '' PlanarDiskRegion.diskImage D = Plane.closedSquare 0 1 ∧
      F '' PlanarDiskRegion.diskInterior D = Plane.openSquare 0 1 := by
  have hC := PlanarDiskRegion.isJordanCurve_boundary D
  obtain ⟨e⟩ := hC.homeomorph_modelCurve
  obtain ⟨F,hF⟩ := jordan_schoenflies_of_homeomorph hC isJordanCurve_modelCurve e
  have hFC : F '' PlanarDiskRegion.boundary D = modelCurve := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [hF ⟨x,hx⟩]
      exact (e ⟨x,hx⟩).property
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      refine ⟨x.val,x.property,?_⟩
      rw [hF x]
      exact congrArg (fun z : modelCurve => z.val) hx
  refine ⟨F,hFC,?_,?_⟩
  · rw [PlanarDiskRegion.diskImage_eq_boundary_union_inside, Set.image_union,
      image_inside, hFC, modelCurve_union_inside]
  · rw [PlanarDiskRegion.diskInterior_eq_inside, image_inside, hFC, inside_modelCurve]

end WP.Topology.PlanarSquareNormalization
