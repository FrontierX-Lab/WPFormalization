import Papers.WP.Proof.Local.HullComponents.Cover

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.HullComponents
open WP.V5.Local WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- The real hull interior of one genuine connected finite trace graph lift
is EXACTLY a component of the full preimage of its projected support. The
whole preimage cover, disjoint interiors and interior connectivity are proved;
no support lift/component identification is an interface field. -/
theorem hull_interior_eq_support_component (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (F : Finset B.curves.Primitive) (hConnected : IsPreconnected (carrier B F))
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B F))
    (p : UpperHalfPlane) (hp : p ∈ interior (closedGeodesicHull (liftedCarrierComponent B F c))) :
    connectedComponentIn (B.surface.project ⁻¹'
      (B.surface.project '' interior (closedGeodesicHull (liftedCarrierComponent B F c)))) p=
        interior (closedGeodesicHull (liftedCarrierComponent B F c)) := by
  let U := fun d : ConnectedComponents (B.surface.project ⁻¹' carrier B F) =>
    interior (closedGeodesicHull (liftedCarrierComponent B F d))
  let Z := B.surface.project ⁻¹' (B.surface.project '' U c)
  have hCover : Z=⋃ d, U d := projected_hull_preimage_eq_union B hc F hConnected c
  have hSubset (d) : U d ⊆ Z := by
    rw [hCover]
    exact subset_iUnion U d
  have hCompl : ({z : Z | z.val ∈ U c})ᶜ=
      ⋃ d, ⋃ (_ : d ≠ c), {z : Z | z.val ∈ U d} := by
    ext z
    simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · intro hzC
      obtain ⟨d,hzd⟩ := mem_iUnion.mp (hCover.subset z.property)
      have hdc : d ≠ c := by intro he; exact hzC (he ▸ hzd)
      exact ⟨d,hdc,hzd⟩
    · rintro ⟨d,hdc,hzd⟩ hzc
      exact Set.disjoint_left.mp
        (original_distinct_component_hull_interiors_disjoint B hc l F d c hdc) hzd hzc
  have hClopen : IsClopen {z : Z | z.val ∈ U c} := by
    constructor
    · apply isOpen_compl_iff.mp
      rw [hCompl]
      exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior.preimage continuous_subtype_val
    · exact isOpen_interior.preimage continuous_subtype_val
  have hpZ : p ∈ Z := hSubset c hp
  have hSub : connectedComponentIn Z p ⊆ U c := by
    have hC : connectedComponent (⟨p,hpZ⟩ : Z) ⊆ {z : Z | z.val ∈ U c} :=
      isPreconnected_connectedComponent.subset_isClopen hClopen
        ⟨⟨p,hpZ⟩,mem_connectedComponent,hp⟩
    intro z hz
    rw [connectedComponentIn_eq_image hpZ] at hz
    obtain ⟨q,hq,rfl⟩ := hz
    exact hC hq
  exact Subset.antisymm hSub ((hull_interior_preconnected _).subset_connectedComponentIn hp (hSubset c))

end WP.V5.Local.HullComponents
