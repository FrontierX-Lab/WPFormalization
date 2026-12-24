import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCircle
import Papers.WP.Proof.Geometry.ActualCorePrescribedDisk

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.PlanarJordanBridge WP.Topology.CyclicArcCircle
open WP.Geometry.HyperbolicDirichlet.CoreMatching

namespace WP.Geometry.HyperbolicModel.FiniteCut

/-- Compactness inside the open Klein disk excludes all ideal-circle boundary points. -/
theorem compact_klein_frontier (A : Set ℍ) (hA : IsCompact A) :
    klein '' frontier A = frontier (klein '' A) := by
  have hc : IsClosed (klein '' A) := (hA.image continuous_klein).isClosed
  have he : klein ⁻¹' frontier (klein '' A) = frontier A := by
    rw [isOpenMap_klein_actual.preimage_frontier_eq_frontier_preimage continuous_klein,
      klein_injective.preimage_image]
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change x ∈ klein ⁻¹' frontier (klein '' A)
    rw [he]
    exact hx
  · intro y hy
    obtain ⟨x, _, rfl⟩ := (frontier_subset_iff_isClosed.mpr hc) hy
    refine ⟨x, ?_, rfl⟩
    rw [← he]
    exact hy

/-- The whole relative frontier becomes the whole absolute Euclidean frontier. -/
theorem compact_plane_frontier (A : Set ℍ) (hA : IsCompact A) :
    actualCorePlaneChart '' frontier A = frontier (actualCorePlaneChart '' A) := by
  rw [actualCorePlaneChart, image_comp, image_comp, ← Homeomorph.image_frontier,
    compact_klein_frontier A hA]

/-- The original coordinate map detects the actual interior of every upstairs set. -/
theorem planeChart_preimage_interior (A : Set ℍ) :
    actualCorePlaneChart ⁻¹' interior (actualCorePlaneChart '' A) = interior A := by
  rw [isOpenEmbedding_actualCorePlaneChart.isOpenMap.preimage_interior_eq_interior_preimage
      isOpenEmbedding_actualCorePlaneChart.continuous,
    isOpenEmbedding_actualCorePlaneChart.injective.preimage_image]

/-- A proved circle on the full upstairs frontier gives a genuine planar Jordan curve. -/
theorem compact_frontier_isJordanCurve (A : Set ℍ) (hA : IsCompact A)
    (e : AddCircle (1 : ℝ) ≃ₜ frontier A) :
    Schoenflies.IsJordanCurve (frontier (actualCorePlaneChart '' A)) := by
  let k := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
  let g : C(sphere (0 : ℂ) 1, Schoenflies.Plane) :=
    ⟨fun z => actualCorePlaneChart (e (k z)),
      isOpenEmbedding_actualCorePlaneChart.continuous.comp
        (continuous_subtype_val.comp (e.continuous.comp k.continuous))⟩
  have hg : Function.Injective g := isOpenEmbedding_actualCorePlaneChart.injective.comp
    (Subtype.val_injective.comp (e.injective.comp k.injective))
  have hr : range g = frontier (actualCorePlaneChart '' A) := by
    rw [← compact_plane_frontier A hA]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e (k t), (e (k t)).property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, ht⟩ := e.surjective ⟨x, hx⟩
      refine ⟨k.symm t, ?_⟩
      simp only [g, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply, ht]
  exact hr ▸ isJordanCurve_range g hg

/-- The bounded Jordan fill equals the actual coordinate image, without a shape hypothesis. -/
theorem compact_plane_jordan_closed_fill (A : Set ℍ) (hA : IsCompact A)
    (hi : (interior A).Nonempty) (e : AddCircle (1 : ℝ) ≃ₜ frontier A) :
    actualCorePlaneChart '' A = frontier (actualCorePlaneChart '' A) ∪
      Schoenflies.inside (frontier (actualCorePlaneChart '' A)) := by
  apply compact_eq_jordan_closed_fill
  · exact hA.image isOpenEmbedding_actualCorePlaneChart.continuous
  · obtain ⟨x, hx⟩ := hi
    exact ⟨actualCorePlaneChart x,
      isOpenEmbedding_actualCorePlaneChart.isOpenMap.image_interior_subset A ⟨x, hx, rfl⟩⟩
  · exact compact_frontier_isJordanCurve A hA e

/-- A real closed disk with actual inverse and exact frontier/interior tests. -/
theorem exists_compact_klein_diskHomeomorph (A : Set ℍ) (hA : IsCompact A)
    (hi : (interior A).Nonempty) (e : AddCircle (1 : ℝ) ≃ₜ frontier A) :
    ∃ p : PiDisk ≃ₜ A,
      (∀ x : PiDisk, (p x).val ∈ frontier A ↔ x.val ∈ sphere 0 1) ∧
      (∀ x : PiDisk, (p x).val ∈ interior A ↔ x.val ∈ ball 0 1) := by
  let S := actualCorePlaneChart '' A
  let C := frontier S
  have hfill : S = C ∪ Schoenflies.inside C := compact_plane_jordan_closed_fill A hA hi e
  have hinside : Schoenflies.inside C = interior S := by
    rw [← self_sdiff_frontier S]
    change Schoenflies.inside C = S \ C
    rw [hfill]
    ext x
    constructor
    · intro hx
      exact ⟨Or.inr hx, Schoenflies.inside_subset_compl hx⟩
    · rintro ⟨hx, hn⟩
      exact hx.resolve_left hn
  obtain ⟨d, hdF, hdI⟩ := exists_jordanFillDiskHomeomorph C
    (compact_frontier_isJordanCurve A hA e)
  let j : A ≃ₜ S := isOpenEmbedding_actualCorePlaneChart.toIsEmbedding.homeomorphImage A
  let p : PiDisk ≃ₜ A := d.trans ((Homeomorph.setCongr hfill.symm).trans j.symm)
  have hp (x : PiDisk) : actualCorePlaneChart (p x) = (d x).val :=
    congrArg Subtype.val (j.apply_symm_apply ((Homeomorph.setCongr hfill.symm) (d x)))
  refine ⟨p, ?_, ?_⟩
  · intro x
    rw [← hdF x]
    constructor
    · intro hx
      have hm : actualCorePlaneChart (p x) ∈ C := by
        dsimp only [C, S]
        rw [← compact_plane_frontier A hA]
        exact ⟨p x, hx, rfl⟩
      rwa [hp] at hm
    · intro hx
      have hm : actualCorePlaneChart (p x) ∈ C := by rwa [hp]
      dsimp only [C, S] at hm
      rw [← compact_plane_frontier A hA] at hm
      obtain ⟨y, hy, he⟩ := hm
      exact isOpenEmbedding_actualCorePlaneChart.injective he ▸ hy
  · intro x
    have hm : (p x).val ∈ interior A ↔ actualCorePlaneChart (p x) ∈ interior S := by
      rw [← planeChart_preimage_interior A]
      rfl
    have hm' : (p x).val ∈ interior A ↔ (d x).val ∈ interior S := by
      simpa only [hp] using hm
    exact hm'.trans ((Iff.of_eq (congrArg (fun U : Set Schoenflies.Plane =>
      (d x).val ∈ U) hinside)).symm.trans (hdI x))

/-- The actual standard complex closed disk, retaining the exact ball and sphere tests. -/
theorem exists_compact_complex_diskHomeomorph (A : Set ℍ) (hA : IsCompact A)
    (hi : (interior A).Nonempty) (e : AddCircle (1 : ℝ) ≃ₜ frontier A) :
    ∃ p : closedBall (0 : ℂ) 1 ≃ₜ A,
      (∀ x : closedBall (0 : ℂ) 1, (p x).val ∈ frontier A ↔ x.val ∈ sphere 0 1) ∧
      (∀ x : closedBall (0 : ℂ) 1, (p x).val ∈ interior A ↔ x.val ∈ ball 0 1) := by
  obtain ⟨p, hpF, hpI⟩ := exists_compact_klein_diskHomeomorph A hA hi e
  refine ⟨WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph.trans p, ?_, ?_⟩
  · intro x
    exact (hpF _).trans (WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph_sphere x)
  · intro x
    exact (hpI _).trans (WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph_ball x)

end WP.Geometry.HyperbolicModel.FiniteCut
