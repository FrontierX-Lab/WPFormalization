import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineEdgeTwistSpectator
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeChamberTranslate
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! The actual native factors obtained from the two crossing arcs carry
their exact original fine-edge spectator length. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut ConvexDomain

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Γ" => R.val
local notation "Α" => E.axis
local notation "Δ" => l.group
local notation "κ" => (actualReferencePantsCut R l P E).classes
local notation "F" => orderedCut Δ κ

private theorem original_fine_edge_native_chamber_transport
    (z : ℍ) (hz : FiniteCut.cutOpen Δ F z) (d : Δ) (hd : d ∈ pieceStabilizer Δ F z) :
    ∃ x : Vertex Γ Α,
      FiniteCut.cutComponent Δ F z = componentRegion Γ Α x ∧
      frontier (pieceDomain Δ F z) = frontier (componentRegion Γ Α x) ∧
      l.equivalence d ∈ CutTree.componentStabilizer Γ Α x := by
  have hTuple : prescribedNativeTuple Γ l Α = κ := by
    funext j
    exact ((actualReferencePantsCut R l P E).class_eq j).symm
  have hCut := prescribedNativeTuple_cutOpen Γ l Α
  rw [hTuple] at hCut
  have hz' : z ∈ CutTree.cutOpen Γ Α := hCut ▸ hz
  let x : Vertex Γ Α := ConnectedComponents.mk ⟨z,hz'⟩
  have hx : z ∈ componentRegion Γ Α x := ⟨hz',rfl⟩
  have hRegion := prescribedNativeTuple_chamber_eq Γ l Α x hx
  rw [hTuple] at hRegion
  refine ⟨x,hRegion,?_,?_⟩
  · rw [frontier,frontier,(pieceDomain_closed Δ F z).closure_eq,
      pieceDomain_interior_eq_component Δ F z hz,(componentRegion_isOpen Γ Α x).interior_eq,
      pieceDomain,hRegion]
  · rw [mem_componentStabilizer_iff_region]
    have hAct (w : ℍ) : (l.equivalence d : PSL2) • w = (d : SL(2,ℝ)) • w :=
      lift_action (Deck Γ) l d w
    change (fun w : ℍ => (d : SL(2,ℝ)) • w) '' FiniteCut.cutComponent Δ F z =
      FiniteCut.cutComponent Δ F z at hd
    simpa only [hAct,←hRegion] using hd

/-- The fixed physical length of the native two-crossing period is
independent of every different cuff in the original reference. -/
theorem original_spectator_preserves_native_fine_edge_product
    {i j : Fin (pantsDimension g n)} (hij : i ≠ j)
    (d y z : Δ) (u v : ℍ)
    (hu : u ∈ FiniteCut.cutOpen Δ F) (hv : v ∈ FiniteCut.cutOpen Δ F)
    (hUV : FiniteCut.cutComponent Δ F u ≠ FiniteCut.cutComponent Δ F v)
    (huF : axisLift Δ (κ i) d ⊆ frontier (pieceDomain Δ F u))
    (hvF : axisLift Δ (κ i) d ⊆ frontier (pieceDomain Δ F v))
    (hWall : axisLift Δ (κ i) d = FN.axisWall (Α i))
    (hy : y ∈ pieceStabilizer Δ F u) (hz : z ∈ pieceStabilizer Δ F v)
    {L : Fin n → ℝ} (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation E j rho tau t) :
    physicalLength (tau.val.hom (l.equivalence (y*z))) =
      physicalLength (rho.val.hom (l.equivalence (y*z))) := by
  obtain ⟨x,hx,hxF,hxS⟩ := original_fine_edge_native_chamber_transport E l u hu y hy
  obtain ⟨w,hw,hwF,hwS⟩ := original_fine_edge_native_chamber_transport E l v hv z hz
  have hNe : x ≠ w := fun he => hUV (hx.trans (he ▸ hw.symm))
  have hWall₀ : (originalLiftedWall Γ Α i 1).val = axisLift Δ (κ i) d := by
    rw [hWall]
    simp [originalLiftedWall,FN.axisWall]
  rw [map_mul]
  exact original_spectator_preserves_fine_edge_two_sided_word E hij hNe 1
    (hWall₀.symm ▸ hxF ▸ huF) (hWall₀.symm ▸ hwF ▸ hvF) ⟨l.equivalence y,hxS⟩
    ⟨l.equivalence z,hwS⟩ rho tau t hTw

end WP.V5.BoundaryRelabelProposal
