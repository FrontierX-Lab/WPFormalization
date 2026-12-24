import Papers.WP.Proof.Geometry.RealPhysicalVertexFace

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan

/-- Every true closed-disk cyclic chord has a real OPEN midpoint; ideal endpoints
are not assigned H representatives. -/
lemma exists_real_cyclic_open_point {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (o : ℍ) (hcenter : klein o ∈ interior (affineRegion f))
    (hcompact : IsCompact (affineRegion f)) (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
    (i : Fin (affineVertices f).card) :
    ∃ x : ℍ, klein x ∈ openSegment ℝ (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) := by
  let p := orderedAffineVertex f (klein o) hcenter
  let next := finRotate (affineVertices f).card
  have ha := hsub (orderedAffineVertex_extreme f (klein o) hcenter i).1
  have hb := hsub (orderedAffineVertex_extreme f (klein o) hcenter (next i)).1
  have hm : midpoint ℝ (p i) (p (next i)) ∈ ball (0 : ℂ) 1 := by
    simpa only [interior_closedBall'] using
      (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset ha hb
        (orderedAffineVertex_adjacent_ne f hcompact (klein o) hcenter i)
        (midpoint_mem_openSegment (p i) (p (next i)))
  obtain ⟨x, he⟩ := kleinHomeomorph.surjective ⟨_, hm⟩
  have hx := congrArg Subtype.val he
  change klein x = midpoint ℝ (p i) (p (next i)) at hx
  refine ⟨x, ?_⟩
  rw [hx]
  exact midpoint_mem_openSegment (p i) (p (next i))

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcenter : klein o ∈ interior (affineRegion f))
variable (B : Fin (affineVertices f).card → Prop)

/-- The image of independently marked closed REAL cyclic sides in the original surface. -/
def realMarkedSideImage : Set (Space Γ C) :=
  {q | ∃ i, B i ∧ ∃ x : fundamentalDomain Γ C o,
    klein x ∈ segment ℝ (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
    q = fundamentalProjection Γ C o x}

/-- The natural topological side quotient marked by the same index predicate B;
this does not define the mark as the preimage of the desired target boundary. -/
def kleinMarkedFreeSideBoundary : Set (Quotient (realKleinSideGluingSetoid Γ o f hcenter)) :=
  {q | ∃ i, B i ∧ ∃ w : realKleinRegion f,
    w.val ∈ segment ℝ (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
    q = Quotient.mk (realKleinSideGluingSetoid Γ o f hcenter) w}

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hcompact : IsCompact (affineRegion f))
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)
variable (hclass : ∀ i (x : ℍ), klein x ∈ openSegment ℝ
  (orderedAffineVertex f (klein o) hcenter i)
  (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) →
    (x ∈ frontier C ↔ B i))

omit [IsCancelSMul Γ ℍ] in
include hInv hc hclosure hpoint hsub hcompact hconv ho hgeo hclass in
/-- Entire marked REAL-side image is the physical boundary. In the vertex case,
actual halfplane fan geometry supplies an orbit representative on a true physical side. -/
theorem realMarkedSideImage_eq_boundary : realMarkedSideImage Γ C o f hcenter B = boundary Γ C := by
  classical
  let _ := Fintype.ofFinite ι
  apply subset_antisymm
  · rintro q ⟨i, hi, x, hx, rfl⟩
    obtain ⟨w, hw⟩ := exists_real_cyclic_open_point f o hcenter hcompact hsub i
    have hwF := (hclass i w hw).mpr hi
    have hxF := real_closed_chord_physical_of_open_point Γ C o hconv ho hgeo f hclosure
      _ _ (orderedAffineVertex_extreme f (klein o) hcenter i).1
      (orderedAffineVertex_extreme f (klein o) hcenter (finRotate (affineVertices f).card i)).1
      w hw hwF x hx
    change x.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rwa [preimage_frontier Γ C hInv]
  · intro q hq
    obtain ⟨x, hxq⟩ := fundamentalProjection_surjective Γ C o hInv q
    have hxF : x.val ∈ frontier C := by
      rw [← preimage_frontier Γ C hInv]
      change fundamentalProjection Γ C o x ∈ boundary Γ C
      rwa [hxq]
    by_cases hx : klein x ∈ (affineRegion f).extremePoints ℝ
    · obtain ⟨γ, i, he, w, hw, hwF⟩ := real_physical_vertex_incident_open_face Γ C o hInv hc
        f hcenter hclosure hpoint hsub hcompact hconv ho hgeo x hx hxF
      let y := realIncidentPoint Γ C o hInv x γ
      have hxy : fundamentalProjection Γ C o y = fundamentalProjection Γ C o x := by
        apply Subtype.ext
        exact OrbitSurface.projection_smul Γ (γ : Γ)⁻¹ x.val
      refine ⟨i, (hclass i w hw).mp hwF, y, ?_, hxq.symm.trans hxy.symm⟩
      rcases he with he | he
      · rw [he]; exact left_mem_segment ℝ _ _
      · rw [he]; exact right_mem_segment ℝ _ _
    · have hfront : klein x ∈ frontier (affineRegion f) := by
        apply (mem_frontier_iff_notMem_interior ((hpoint x).mp x.property)).mpr
        intro hi
        have hO : IsOpen (klein ⁻¹' interior (affineRegion f)) :=
          isOpen_interior.preimage continuous_klein
        have hOC : klein ⁻¹' interior (affineRegion f) ⊆ C := fun y hy =>
          ((hpoint y).mpr (interior_subset hy)).2
        exact hxF.2 (interior_maximal hOC hO hi)
      rw [true_faces_frontier_cover f hcompact] at hfront
      obtain ⟨d, hd⟩ := mem_iUnion.mp (hfront.resolve_left hx)
      obtain ⟨i, hi⟩ := cyclicTrueFace_surjective f hcompact (klein o) hcenter d
      have hopen : klein x ∈ openSegment ℝ (orderedAffineVertex f (klein o) hcenter i)
          (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) := by
        rw [← cyclicTrueFace_open_eq (o := o) (f := f) (hcompact := hcompact)
          (hcenter := hcenter) i, hi]
        exact hd
      exact ⟨i, (hclass i x hopen).mp hxF, x, openSegment_subset_segment ℝ _ _ hopen, hxq.symm⟩

include hclass in
/-- The SAME genuinely constructed topological homeomorphism is a physical PAIR
homeomorphism. An arbitrary bare homeomorphism is not assumed to preserve boundary. -/
theorem realKleinSideGluingHomeomorph_mem_marked_boundary
    (q : Quotient (realKleinSideGluingSetoid Γ o f hcenter)) :
    q ∈ kleinMarkedFreeSideBoundary Γ o f hcenter B ↔
      realKleinSideGluingHomeomorph Γ C o f hcenter hpoint hInv hc hclosure hsub hcompact
        hconv ho hgeo q ∈ boundary Γ C := by
  let e := realKleinDomainHomeomorph Γ C o f hpoint
  let H := realKleinSideGluingHomeomorph Γ C o f hcenter hpoint hInv hc hclosure hsub hcompact
    hconv ho hgeo
  have himage := realMarkedSideImage_eq_boundary Γ C o f hcenter B hInv hc hclosure hpoint
    hsub hcompact hconv ho hgeo hclass
  constructor
  · rintro ⟨i, hi, w, hw, rfl⟩
    rw [realKleinSideGluingHomeomorph_mk, ← himage]
    let x := e.symm w
    have hx : klein x = w.val := realKleinDomainHomeomorph_symm_coe Γ C o f hpoint w
    exact ⟨i, hi, x, hx.symm ▸ hw, rfl⟩
  · intro hq
    have hi : H q ∈ realMarkedSideImage Γ C o f hcenter B := himage.symm ▸ hq
    obtain ⟨i, hB, x, hx, he⟩ := hi
    let w := e x
    have hHw : H (Quotient.mk (realKleinSideGluingSetoid Γ o f hcenter) w) =
        fundamentalProjection Γ C o x := by
      rw [realKleinSideGluingHomeomorph_mk]
      change fundamentalProjection Γ C o (e.symm (e x)) = _
      rw [Homeomorph.symm_apply_apply]
    exact ⟨i, hB, w, hx, H.injective (he.trans hHw.symm)⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
