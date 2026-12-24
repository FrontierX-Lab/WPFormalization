import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Periods

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CompactCoreBoundary
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Actual projected upstairs frontier equals the physical frontier in the
COMPLETE orbit quotient, not the frontier of univ in a core subtype. -/
theorem projected_frontier_eq (C : Set ℍ) (hi : Invariant Γ C) :
    OrbitSurface.projection Γ '' frontier C = frontier (imageDomain Γ C) := by
  rw [← preimage_frontier Γ C hi]
  exact Set.image_preimage_eq _ (OrbitSurface.projection_surjective Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Transfer compactness of the actual projected frontier to the exact
physical boundary subtype used by the existing geometric factories. -/
theorem boundary_compact_of_projected_frontier (C : Set ℍ) (hi : Invariant Γ C)
    (hc : IsClosed C) (hB : IsCompact (OrbitSurface.projection Γ '' frontier C)) :
    IsCompact (boundary Γ C) := by
  rw [projected_frontier_eq Γ C hi] at hB
  let : CompactSpace ↥(frontier (imageDomain Γ C)) := isCompact_iff_compactSpace.mp hB
  exact isCompact_iff_compactSpace.mpr (boundaryAmbientHomeomorph Γ C hi hc).symm.compactSpace

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Compactness of the physical boundary and its local circle topology
prove finitely many actual connected components. -/
theorem finite_boundary_components_of_boundaryCompact (C : Set ℍ)
    (hi : Invariant Γ C) (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) : Finite (ConnectedComponents (boundary Γ C)) := by
  let : CompactSpace (boundary Γ C) := isCompact_iff_compactSpace.mp hB
  let : LocallyConnectedSpace (boundary Γ C) := boundary_locallyConnected Γ C hi hc hgeo
  infer_instance

lemma boundaryClassComponent_surjective_of_boundaryCompact (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    Function.Surjective (boundaryClassComponent Γ C hInv hc) := by
  intro k
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe k
  obtain ⟨w, hw⟩ := (boundaryProjection_openQuotient Γ C hInv hc).surjective z
  obtain ⟨P, hwP, hP⟩ := normalized_complete_boundary C hgeo w w.property
  obtain ⟨u, hu⟩ := exists_boundary_primitiveAxis_of_boundaryCompact Γ C hInv hc hgeo hB P hP
  have hc' : Classes.trace Γ (Classes.classOf Γ u) ⊆ frontier (imageDomain Γ C) := by
    rw [Classes.trace_classOf, hu]
    rintro _ ⟨x, hx, rfl⟩
    rw [← mem_preimage, preimage_frontier Γ C hInv]
    exact hP hx
  let c : BoundaryPrimitiveClass Γ C := ⟨Classes.classOf Γ u, hc'⟩
  refine ⟨c, ?_⟩
  apply ConnectedComponents.coe_eq_coe'.mpr
  have hz : z.val.val ∈ Classes.trace Γ c.val := by
    change z.val.val ∈ Classes.trace Γ (Classes.classOf Γ u)
    rw [Classes.trace_classOf, hu]
    exact ⟨w, hwP, congrArg (fun x : boundary Γ C => x.val.val) hw⟩
  have hz' : z ∈ connectedComponent (boundaryClassPoint Γ C hInv hc c) := by
    rw [← boundaryClassTrace_component Γ C hInv hc hgeo c]
    exact hz
  rw [← connectedComponent_eq hz']
  exact mem_connectedComponent

/-- Exact boundary components and exact original primitive boundary classes. -/
def boundaryComponentsEquivPrimitive_of_boundaryCompact (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    ConnectedComponents (boundary Γ C) ≃ BoundaryPrimitiveClass Γ C :=
  (Equiv.ofBijective (boundaryClassComponent Γ C hInv hc)
    ⟨boundaryClassComponent_injective Γ C hInv hc hgeo,
      boundaryClassComponent_surjective_of_boundaryCompact Γ C hInv hc hgeo hB⟩).symm


/-- The entire native primitive boundary-class set is finite. No cutoff,
ambient source or full core compactness is assumed. -/
theorem finite_boundary_classes (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    Set.Finite {c : Classes.Primitive Γ | Classes.trace Γ c ⊆ frontier (imageDomain Γ C)} := by
  let : Finite (ConnectedComponents (boundary Γ C)) :=
    finite_boundary_components_of_boundaryCompact Γ C hi hc hgeo hB
  let : Finite (BoundaryPrimitiveClass Γ C) := Finite.of_equiv _
    (boundaryComponentsEquivPrimitive_of_boundaryCompact Γ C hi hc hgeo hB)
  apply (Set.finite_range (fun c : BoundaryPrimitiveClass Γ C => c.val)).subset
  intro c hc'
  exact ⟨⟨c, hc'⟩, rfl⟩

/-- A complete finite native boundary catalogue, with its actual classes. -/
def boundaryClasses (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) : Finset (Classes.Primitive Γ) :=
  (finite_boundary_classes Γ C hi hc hgeo hB).toFinset

theorem mem_boundaryClasses (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) (c : Classes.Primitive Γ) :
    c ∈ boundaryClasses Γ C hi hc hgeo hB ↔ Classes.trace Γ c ⊆ frontier (imageDomain Γ C) :=
  Set.Finite.mem_toFinset _

/-- The complete finite catalogue exhausts the actual entire physical
frontier, including every point of every boundary circle. -/
theorem boundaryClasses_union (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    (⋃ c ∈ boundaryClasses Γ C hi hc hgeo hB, Classes.trace Γ c) =
      frontier (imageDomain Γ C) := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨c, hcF, hp⟩ := mem_iUnion₂.mp hp
    exact (mem_boundaryClasses Γ C hi hc hgeo hB c).mp hcF hp
  · intro p hp
    obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Γ p
    have hx : x ∈ frontier C := by
      rw [← preimage_frontier Γ C hi]
      exact hp
    obtain ⟨P, hxP, hP⟩ := normalized_complete_boundary C hgeo x hx
    obtain ⟨u, hu⟩ := exists_boundary_primitiveAxis_of_boundaryCompact Γ C hi hc hgeo hB P hP
    have hcB : Classes.trace Γ (Classes.classOf Γ u) ⊆ frontier (imageDomain Γ C) := by
      rw [Classes.trace_classOf, hu]
      rintro _ ⟨y, hy, rfl⟩
      rw [← mem_preimage, preimage_frontier Γ C hi]
      exact hP hy
    apply mem_iUnion₂.mpr
    refine ⟨Classes.classOf Γ u, (mem_boundaryClasses Γ C hi hc hgeo hB _).mpr hcB, ?_⟩
    rw [Classes.trace_classOf, hu]
    exact ⟨x, hxP, rfl⟩

end WP.V5.Stage1.CompactCoreBoundary
