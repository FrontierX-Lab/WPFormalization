import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.Collars
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCyclesConcrete
import Mathlib.Topology.Connected.LocallyPathConnected

/-! The actual compact collared neighborhood is locally path-connected,
including its physical boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u w
open Set Topology Filter

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.StrongTrace

private theorem path_neighborhood_of_open_embedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    (f : Y → X) (hf : IsOpenEmbedding f) (x : Y) (U : Set X) (hU : U ∈ 𝓝 (f x)) :
    ∃ V : Set X, V ∈ 𝓝 (f x) ∧ IsPathConnected V ∧ V ⊆ U := by
  obtain ⟨V,⟨hV,hVPath⟩,hSub⟩ := (path_connected_basis x).mem_iff.mp
    (hf.continuous.continuousAt.preimage_mem_nhds hU)
  refine ⟨f '' V,?_,hVPath.image hf.continuous,image_subset_iff.mpr hSub⟩
  have hv : f '' V ∈ (𝓝 x).map f := Filter.image_mem_map hV
  rwa [hf.map_nhds_eq] at hv

/-- Both the ordinary interior and each actual boundary collar admit
open path-connected neighborhoods in the same compact region. -/
theorem collared_neighborhood_locallyPathConnected {X : Type u} [MetricSpace X] [LocallyPathConnectedSpace X]
    (N : EmbeddedNetwork.{u,w} X) (D : NeighborhoodData N) (hC : SpineCollars D) :
    LocallyPathConnectedSpace D.region := by
  refine ⟨fun x => ?_⟩
  rw [hasBasis_self]
  intro U hU
  by_cases hx : x.val ∈ interior D.region
  · let V : Set D.region := Subtype.val ⁻¹' interior D.region
    let e : interior D.region ≃ₜ V :=
      { toFun := fun p => ⟨⟨p.val,interior_subset p.property⟩,p.property⟩
        invFun := fun p => ⟨p.val.val,p.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let : LocallyPathConnectedSpace (interior D.region) := isOpen_interior.locallyPathConnectedSpace
    let f : interior D.region → D.region := fun a => (e a).val
    have hV : IsOpen V := isOpen_interior.preimage continuous_subtype_val
    have hf : IsOpenEmbedding f := hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
    exact path_neighborhood_of_open_embedding f hf ⟨x.val,hx⟩ U hU
  · obtain ⟨E,_⟩ := hC
    have hNot : x.val ∉ N.support := fun h => hx (D.support_interior h)
    let p := E.symm ⟨x,hNot⟩
    let c := boundaryWalkCycle N D.rotation p.1
    let e := canonicalCycleCircleHomeomorph N D.rotation c
    let j : LoopCircle → BoundaryWalkSpace N D.rotation := fun a => (e a).val
    have hOpen : IsOpen {w : BoundaryWalkSpace N D.rotation | boundaryWalkCycle N D.rotation w = c} :=
      (isOpen_discrete ({c} : Set (D.rotation.BoundaryCycle N))).preimage
        (boundaryWalkCycle N D.rotation).continuous
    have hj : IsOpenEmbedding j := hOpen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
    let f : LoopCircle × Ici (0:ℝ) → D.region := fun a => (E (j a.1,a.2)).val
    have hSuppOpen : IsOpen {y : D.region | y.val ∉ N.support} :=
      N.support_compact.isClosed.isOpen_compl.preimage continuous_subtype_val
    have hf : IsOpenEmbedding f := hSuppOpen.isOpenEmbedding_subtypeVal.comp
      (E.isOpenEmbedding.comp (hj.prodMap IsOpenEmbedding.id))
    let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
    let : LocallyPathConnectedSpace LoopCircle := by unfold LoopCircle; infer_instance
    let : LocallyPathConnectedSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).locallyPathConnectedSpace
    let q := (e.symm ⟨p.1,rfl⟩,p.2)
    have hq : f q = x := by
      change (E ((e (e.symm ⟨p.1,rfl⟩)).val,p.2)).val = x
      rw [e.apply_symm_apply,Prod.eta]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨x,hNot⟩)
    rw [← hq] at hU ⊢
    exact path_neighborhood_of_open_embedding f hf q U hU

end WP.V5.Stage1.LeafNeighborhood
