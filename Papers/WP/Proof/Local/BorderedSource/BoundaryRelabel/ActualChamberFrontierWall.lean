import Papers.WP.Proof.Local.CutTree.WallGerms

/-! A connected entire geodesic in the frontier of an actual cut
chamber lies in one genuine selected lifted wall. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.CutTree

variable (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ) (hA : IsSimpleCut Γ A)

/-- The frontier of the actual closed open-component closure lies
entirely on the original lifted wall union. -/
theorem original_chamber_frontier_mem_lifted_wall
    (v : Vertex Γ A) {x : ℍ} (hx : x ∈ frontier (closure (componentRegion Γ A v))) :
    ∃ L : LiftedWall Γ A, x ∈ L.val := by
  classical
  by_contra hNo
  have hxOpen : x ∈ cutOpen Γ A := by
    apply (mem_cutOpen_iff_wallValue Γ A x).mpr
    intro L hL
    exact hNo ⟨L,(wallValue_eq_zero_iff Γ A L x).mp hL⟩
  obtain ⟨p,hp⟩ := ConnectedComponents.surjective_coe v
  let V := connectedComponent p
  have hImage : (Subtype.val : CutPoint Γ A → ℍ) '' V = componentRegion Γ A v := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      refine ⟨q.property,?_⟩
      exact (ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq_iff_mem.mpr hq)).trans hp
    · rintro ⟨hy,hvy⟩
      refine ⟨⟨y,hy⟩,?_,rfl⟩
      exact connectedComponent_eq_iff_mem.mp (ConnectedComponents.coe_eq_coe.mp (hvy.trans hp.symm))
  have hClosed : IsClosed V := isClosed_connectedComponent
  have hPre : (Subtype.val : CutPoint Γ A → ℍ) ⁻¹' closure (componentRegion Γ A v) = V := by
    rw [←hImage,←IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hClosed.closure_eq]
  let q : CutPoint Γ A := ⟨x,hxOpen⟩
  have hqx : q ∈ V := by
    rw [←hPre]
    change x ∈ closure (componentRegion Γ A v)
    have hX : x ∈ closure (closure (componentRegion Γ A v)) := hx.1
    rwa [closure_closure] at hX
  have hxV : x ∈ componentRegion Γ A v := hImage ▸ mem_image_of_mem Subtype.val hqx
  have hxI : x ∈ interior (componentRegion Γ A v) := by
    rwa [(componentRegion_isOpen Γ A v).interior_eq]
  have hInt : x ∈ interior (closure (componentRegion Γ A v)) := interior_mono subset_closure hxI
  exact hx.2 hInt

include hA in
/-- One lifted wall contains the whole original geodesic lying on an
actual closed chamber frontier. -/
theorem original_frontier_geodesic_contained_in_one_lifted_wall
    (v : Vertex Γ A) (a : ℝ → ℍ) (ha : Continuous a)
    (hAxis : range a ⊆ frontier (closure (componentRegion Γ A v))) :
    ∃ L : LiftedWall Γ A, range a ⊆ L.val := by
  obtain ⟨L,hL⟩ := original_chamber_frontier_mem_lifted_wall Γ A v (hAxis (mem_range_self 0))
  let I := a ⁻¹' L.val
  have hCl : IsClosed I := (native_lifted_wall_closed Γ A L).preimage ha
  have hO : IsOpen I := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    obtain ⟨U,hU,hUs,_,hDis⟩ := exists_wall_germ Γ A hA L hs
    refine Filter.mem_of_superset ((hU.preimage ha).mem_nhds hUs) (fun t ht => ?_)
    obtain ⟨M,hM⟩ := original_chamber_frontier_mem_lifted_wall Γ A v (hAxis (mem_range_self t))
    by_cases h : M = L
    · change a t ∈ L.val
      exact h ▸ hM
    · exact (Set.disjoint_left.mp (hDis M h) ht hM).elim
  have hAll : I = univ := IsClopen.eq_univ ⟨hCl,hO⟩ ⟨0,hL⟩
  refine ⟨L,?_⟩
  rintro _ ⟨s,rfl⟩
  change s ∈ I
  rw [hAll]
  trivial

#print axioms original_chamber_frontier_mem_lifted_wall
#print axioms original_frontier_geodesic_contained_in_one_lifted_wall

end WP.V5.BoundaryRelabelProposal
