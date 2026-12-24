import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Components
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveLoopMinimum

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FreeLoops
open Axial Axial.Classification Axial.PrimitiveRoots ConvexDomain
open WP.V5.Stage1.CutNeighborhood
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ

omit [DiscreteTopology ↥Γ] [IsCancelSMul ↥Γ ℍ] in
private theorem ambientComponent_contains_no_cut_trace
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (b : Classes.Primitive Γ) (hb : b ∈ F) :
    Disjoint (ambientComponentImage Γ F z) (Classes.trace Γ b) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ h
  exact cutComponent_subset Γ F z hx ⟨b,hb,h⟩

private theorem carried_oriented_cut_loop_incident
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (b : Classes.Primitive Γ) (hb : b ∈ F) (f : ClosedLoop (OrbitSurface Γ))
    (hf : (primitiveLoop Γ (Classes.representative Γ b)).FreelyHomotopic f)
    (hF : f.trace ⊆ ambientComponentImage Γ F z) :
    Classes.trace Γ b ⊆ frontier (ambientComponentImage Γ F z) := by
  let B := Classes.representative Γ b
  let γ := (deckEquiv Γ).symm B.deck
  have hdeck : B.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply B.deck).symm
  have hγ := representedAxis_hyperbolic Γ B γ hdeck
  obtain ⟨G,hG,hEnd⟩ := exists_lift_of_freelyHomotopic Γ _ _ hf
    (primitiveLift Γ B) rfl γ (primitiveLift_endpoints Γ B)
  let x := G 0
  have hCut : range G ⊆ cutOpen Γ F := by
    rintro _ ⟨s,rfl⟩ ⟨c,hc,hcG⟩
    have hgs : π (G s) = f.map s := congrFun hG s
    exact Set.disjoint_left.mp (ambientComponent_contains_no_cut_trace Γ F z c hc)
      (hgs ▸ hF (mem_range_self (f := f.map) s)) hcG
  have hx : x ∈ cutOpen Γ F := hCut (mem_range_self 0)
  have hLift : range G ⊆ cutComponent Γ F x :=
    (isPreconnected_range G.continuous).subset_connectedComponentIn (mem_range_self 0) hCut
  have hDest : (γ : SL(2,ℝ)) • x ∈ cutComponent Γ F x := hEnd ▸ hLift (mem_range_self 1)
  have hγG : (γ : SL(2,ℝ)) ∈ pieceGroup Γ F x :=
    Subgroup.mem_map.mpr ⟨γ,mem_pieceStabilizer_of_point Γ F x γ x
      (mem_cutComponent Γ F x hx) hDest,rfl⟩
  let γ' : pieceGroup Γ F x := ⟨γ,hγG⟩
  let D := pieceDomain Γ F x
  have hD : range B.axis ⊆ D := by
    rw [representedAxis_range_eq Γ B γ hγ hdeck]
    rintro _ ⟨t,rfl⟩
    exact hyperbolicAxis_mem (pieceGroup Γ F x) D (pieceDomain_invariant Γ F x)
      (pieceDomain_closed Γ F x) (pieceDomain_geodesicallyConvex Γ F x)
      ((pieceDomain_interior_nonempty Γ F x hx).mono interior_subset) γ' hγ t
  have hProjX : π x ∈ ambientComponentImage Γ F z := by
    rw [show π x = f.map 0 from congrFun hG 0]
    exact hF (mem_range_self (f := f.map) 0)
  obtain ⟨y,hy,hxy⟩ := hProjX
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ y x).mp hxy
  have hSame : ambientComponentImage Γ F x = ambientComponentImage Γ F z := by
    have hMem : x ∈ cutComponent Γ F (δ • z) := by
      rw [← image_cutComponent Γ F δ z hz]
      exact ⟨y,hy,hδ⟩
    have hEq := cutComponent_eq_of_mem Γ F (δ • z) x hMem
    have hImage := congrArg (fun U => π '' U) hEq
    exact hImage.symm.trans (ambient_component_image_deck Γ F z hz δ)
  have hClosure : π '' D ⊆ closure (ambientComponentImage Γ F z) := by
    rw [← hSame]
    exact image_closure_subset_closure_image (OrbitSurface.continuous_projection Γ)
  rintro p ⟨q,hq,rfl⟩
  refine ⟨hClosure ⟨q,hD hq,rfl⟩,?_⟩
  intro hp
  have hq' : π q ∈ Classes.trace Γ b := ⟨q,hq,rfl⟩
  exact Set.disjoint_left.mp (ambientComponent_contains_no_cut_trace Γ F z b hb) (interior_subset hp) hq'

/-- If an actual primitive cuff has a free representative in one open
cut component, the true cuff belongs to that component's frontier.
The argument uses the actual convex domain and the loop's lifted deck
endpoint, so the projection never guesses a cut label. -/
theorem moving_edge_carried_cut_cuff_in_actual_frontier
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (b : Classes.Primitive Γ) (hb : b ∈ F) (f : ClosedLoop (OrbitSurface Γ))
    (hf : (primitiveLoop Γ (Classes.representative Γ b)).UnorientedFreelyHomotopic f)
    (hF : f.trace ⊆ ambientComponentImage Γ F z) :
    Classes.trace Γ b ⊆ frontier (ambientComponentImage Γ F z) := by
  rcases hf with h | h
  · exact carried_oriented_cut_loop_incident Γ F z hz b hb f h hF
  · have he : f.reverse.trace = f.trace := by
      change range (f.map ∘ unitInterval.symm) = range f.map
      rw [range_comp,unitInterval.symm_bijective.surjective.range_eq,image_univ]
    exact carried_oriented_cut_loop_incident Γ F z hz b hb f.reverse h (he.symm ▸ hF)

end WP.V5.Stage1.LeafNeighborhood
