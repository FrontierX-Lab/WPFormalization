import Papers.WP.Proof.Geometry.CompactConvexFundamentalDomain

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open Axial WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (C : Set ℍ) (o : ℍ)

/-- Compactness gives finitely many genuine complete C-boundary lines meeting K. -/
theorem exists_fundamental_boundary_line_cover (hInv : Invariant Γ C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    ∃ P : Finset SL(2, ℝ),
      (∀ p ∈ P, range (conjugateAxis p) ⊆ frontier C) ∧
      fundamentalDomain Γ C o ∩ frontier C ⊆ ⋃ p ∈ P, range (conjugateAxis p) := by
  classical
  let A := fundamentalDomain Γ C o ∩ frontier C
  have hA : IsCompact A := (fundamentalDomain_compact Γ C o hInv hQ).inter_right
    isClosed_frontier
  choose p hp hpC using fun z : A => normalized_complete_boundary C hgeo z z.property.2
  choose U hU hzU hEq using fun z : A =>
    boundaryLine_local C hgeo (p z) (hpC z) (Classical.choose (hp z))
  have hzU' (z : A) : z.val ∈ U z := by
    have hz := Classical.choose_spec (hp z)
    exact hz ▸ hzU z
  obtain ⟨I, hI⟩ := hA.elim_finite_subcover U hU (fun z hz =>
    mem_iUnion.mpr ⟨⟨z, hz⟩, hzU' ⟨z, hz⟩⟩)
  refine ⟨I.image p, ?_, ?_⟩
  · intro P hP
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hP
    exact hpC z
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI hz)
    obtain ⟨hiI, hzUi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨p i, mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨i, hiI, rfl⟩, (hEq i).subset ⟨hzUi, hz.2⟩ |>.2⟩⟩

/-- The relative attaching base contains seams as well as actual physical boundary. -/
def fundamentalSkeleton : Set (Space Γ C) :=
  fundamentalProjection Γ C o ''
    {z : fundamentalDomain Γ C o | z.val ∈ frontier (fundamentalDomain Γ C o)}

lemma fundamentalSkeleton_closed (hInv : Invariant Γ C) :
    IsClosed (fundamentalSkeleton Γ C o) :=
  fundamentalProjection_closed Γ C o hInv _
    (isClosed_frontier.preimage continuous_subtype_val)

/-- Exactly the C-frontier portion projects to the actual physical boundary of Q. -/
theorem physical_boundary_image (hInv : Invariant Γ C) :
    fundamentalProjection Γ C o '' {z : fundamentalDomain Γ C o | z.val ∈ frontier C} =
      boundary Γ C := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change OrbitSurface.projection Γ z ∈ frontier (imageDomain Γ C)
    change z.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rwa [preimage_frontier Γ C hInv]
  · intro hy
    obtain ⟨z, hz⟩ := fundamentalProjection_surjective Γ C o hInv y
    refine ⟨z, ?_, hz⟩
    rw [← preimage_frontier Γ C hInv]
    change OrbitSurface.projection Γ z ∈ frontier (imageDomain Γ C)
    have he : OrbitSurface.projection Γ z = y.val := congrArg Subtype.val hz
    rw [he]
    exact hy

lemma physical_boundary_subset_skeleton (hInv : Invariant Γ C) (hc : IsClosed C) :
    boundary Γ C ⊆ fundamentalSkeleton Γ C o := by
  rw [← physical_boundary_image Γ C o hInv]
  apply image_mono
  intro z hz
  rw [(fundamentalDomain_closed Γ C o hc).frontier_eq]
  refine ⟨z.property, ?_⟩
  intro hzI
  exact (disjoint_interior_frontier : Disjoint (interior C) (frontier C)).le_bot
    ⟨interior_mono inter_subset_right hzI, hz⟩

omit [DiscreteTopology Γ] in
/-- A finite comparison region has a contact equality at every frontier point. -/
lemma finiteRegion_frontier_contact (G : Finset Γ) (z : ℍ)
    (hz : z ∈ frontier (finiteDirichletRegion Γ o G)) :
    ∃ g ∈ G, dist z o = dist z (g • o) := by
  classical
  have hzG : z ∈ finiteDirichletRegion Γ o G :=
    (frontier_subset_iff_isClosed.mpr (isClosed_finiteRegion Γ o G)) hz
  by_contra h
  push Not at h
  let U : Set ℍ := ⋂ g ∈ G, {w | dist w o < dist w (g • o)}
  have hU : IsOpen U := isOpen_biInter_finset fun g _ =>
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have hzU : z ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq]
    exact fun g hg => lt_of_le_of_ne (hzG g hg) (h g hg)
  have hsub : U ⊆ finiteDirichletRegion Γ o G := by
    intro w hw g hg
    exact (mem_iInter.mp (mem_iInter.mp hw g) hg).le
  have hzI := interior_maximal hsub hU hzU
  exact (disjoint_interior_frontier : Disjoint (interior (finiteDirichletRegion Γ o G))
    (frontier (finiteDirichletRegion Γ o G))).le_bot ⟨hzI, hz⟩

variable [IsCancelSMul Γ ℍ]

/-- Only genuine Dirichlet contacts and genuine C-boundary lines support the actual frontier. -/
theorem exists_fundamental_finite_frontier_support (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    ∃ (G : Finset Γ) (P : Finset SL(2, ℝ)), 1 ∉ G ∧
      fundamentalDomain Γ C o = C ∩ finiteDirichletRegion Γ o G ∧
      (∀ p ∈ P, range (conjugateAxis p) ⊆ frontier C) ∧
      frontier (fundamentalDomain Γ C o) ⊆
        (⋃ g ∈ G, {z ∈ fundamentalDomain Γ C o | dist z o = dist z (g • o)}) ∪
        (⋃ p ∈ P, fundamentalDomain Γ C o ∩ range (conjugateAxis p)) := by
  obtain ⟨G, hG, he⟩ := exists_fundamentalDomain_finite_cut Γ C o hInv hc hconv ho hQ
  obtain ⟨P, hP, hcover⟩ := exists_fundamental_boundary_line_cover Γ C o hInv hgeo hQ
  refine ⟨G, P, hG, he, hP, ?_⟩
  intro z hz
  have hzK : z ∈ fundamentalDomain Γ C o :=
    (frontier_subset_iff_isClosed.mpr (fundamentalDomain_closed Γ C o hc)) hz
  rw [he] at hz
  rcases frontier_inter_subset C (finiteDirichletRegion Γ o G) hz with hC | hF
  · right
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover ⟨hzK, hC.1⟩)
    obtain ⟨hpP, hzp⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hpP, hzK, hzp⟩⟩
  · left
    obtain ⟨g, hgG, hzg⟩ := finiteRegion_frontier_contact Γ o G z hF.2
    exact mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨hgG, hzK, hzg⟩⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
