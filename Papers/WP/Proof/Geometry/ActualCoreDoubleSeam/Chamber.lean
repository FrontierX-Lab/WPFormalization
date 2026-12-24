import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Disjoint
import Papers.WP.Proof.Geometry.ActualCoreInterior.Convex
import Papers.WP.Proof.Geometry.ActualFiniteCutComponents

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreDoubleSeam
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- A closed hyperbolic convex domain with genuine nonempty interior is
the closure of that interior. This is proved through the actual Klein map. -/
theorem closure_interior_domain (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) : closure (interior C) = C := by
  apply Subset.antisymm (closure_minimal interior_subset hc)
  intro x hx
  have hI : (interior (klein '' C)).Nonempty := by
    refine ⟨klein o, ?_⟩
    change o ∈ klein ⁻¹' interior (klein '' C)
    rwa [preimage_interior_klein_image]
  have hEq := (convex_klein_image C hconv).closure_interior_eq_closure_of_nonempty_interior hI
  have hxK : klein x ∈ closure (interior (klein '' C)) :=
    hEq.symm ▸ subset_closure (mem_image_of_mem klein hx)
  have hpre : klein ⁻¹' closure (interior (klein '' C)) = closure (interior C) := by
    rw [klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage continuous_klein,
      preimage_interior_klein_image]
  change x ∈ klein ⁻¹' closure (interior (klein '' C)) at hxK
  exact hpre ▸ hxK

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
  (hB : IsCompact (boundary Γ C))
local notation "E" => wallEvenSL Γ C o ho
local notation "F" => seamClasses Γ C hi hc hconv hgeo o ho hB

theorem seam_cutTrace_eq : FiniteCut.cutTrace E F = wallLeftMap Γ C o ho '' boundary Γ C := by
  rw [← seam_trace_union Γ C hi hc hconv hgeo o ho hB]
  ext p
  simp only [FiniteCut.cutTrace, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨c, hcF, hp⟩
    exact ⟨c, hcF, hp⟩
  · rintro ⟨c, hcF, hp⟩
    exact ⟨c, hcF, hp⟩

/-- The entire original upstairs physical frontier lies in the actual
finite seam cut in the SAME double. -/
theorem frontier_subset_upstairsCut : frontier C ⊆ FiniteCut.upstairsCut E F := by
  intro x hx
  change OrbitSurface.projection E x ∈ FiniteCut.cutTrace E F
  rw [seam_cutTrace_eq]
  let p : C := ⟨x, hc.frontier_subset hx⟩
  refine ⟨restrictedProjection Γ C p, ?_, wallLeftMap_restricted Γ C o ho p⟩
  change OrbitSurface.projection Γ x ∈ frontier (imageDomain Γ C)
  rw [← mem_preimage, preimage_frontier Γ C hi]
  exact hx

/-- The actual core interior is disjoint from the seam. The point-map
injectivity is the proved generic double isometry, not a new field. -/
theorem interior_subset_cutOpen : interior C ⊆ FiniteCut.cutOpen E F := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hP : Function.Injective (wallLeftMap Γ C o ho) :=
    (wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1 (wallGeneratedGroup Γ C o ho).one_mem).injective
  intro x hx
  change x ∉ FiniteCut.upstairsCut E F
  intro hcut
  change OrbitSurface.projection E x ∈ FiniteCut.cutTrace E F at hcut
  rw [seam_cutTrace_eq] at hcut
  obtain ⟨p, hpB, hp⟩ := hcut
  let q : C := ⟨x, interior_subset hx⟩
  have he : p = restrictedProjection Γ C q :=
    hP (hp.trans (wallLeftMap_restricted Γ C o ho q).symm)
  have hxF : x ∈ frontier C := by
    rw [← preimage_frontier Γ C hi]
    change restrictedProjection Γ C q ∈ boundary Γ C
    exact he ▸ hpB
  exact disjoint_interior_frontier.le_bot ⟨hx, hxF⟩

/-- The chosen native core interior is the TRUE connected component of
the complement of the actual finite seam in the SAME even quotient. -/
theorem cutComponent_eq_interior : FiniteCut.cutComponent E F o = interior C := by
  have hSub := interior_subset_cutOpen Γ C hi hc hconv hgeo o ho hB
  have hInt : IsPreconnected (interior C) := CoreInterior.geodesic_convex_interior_preconnected C hconv
  have hRight : interior C ⊆ FiniteCut.cutComponent E F o :=
    hInt.subset_connectedComponentIn ho hSub
  have hPre : IsPreconnected (FiniteCut.cutComponent E F o) := isPreconnected_connectedComponentIn
  have hCover : FiniteCut.cutComponent E F o ⊆ interior C ∪ Cᶜ := by
    intro x hx
    by_cases hxC : x ∈ C
    · left
      apply (mem_interior_iff_notMem_frontier hxC).mpr
      intro hxF
      exact (FiniteCut.cutComponent_subset E F o hx)
        (frontier_subset_upstairsCut Γ C hi hc hconv hgeo o ho hB hxF)
    · exact Or.inr hxC
  have hDis : Disjoint (interior C) Cᶜ :=
    Set.disjoint_left.mpr (fun _ hx hn => hn (interior_subset hx))
  have hLeft := hPre.subset_left_of_subset_union isOpen_interior hc.isOpen_compl hDis hCover
    ⟨o, FiniteCut.mem_cutComponent E F o (hSub ho), ho⟩
  exact Subset.antisymm hLeft hRight

/-- Literal closed-domain equality, obtained from the actual cut component;
no same-core model or chamber dictionary is supplied as a premise. -/
theorem pieceDomain_eq : FiniteCut.pieceDomain E F o = C := by
  change closure (FiniteCut.cutComponent E F o) = C
  rw [cutComponent_eq_interior Γ C hi hc hconv hgeo o ho hB]
  exact closure_interior_domain C hc hconv o ho

end WP.V5.Stage1.CoreDoubleSeam
