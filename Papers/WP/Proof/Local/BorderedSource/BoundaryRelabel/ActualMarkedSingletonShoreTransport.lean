import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutMarkedEquivarianceBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeComponentsBetween

/-! The original reference pair of physical shores transports to the
same labelled singleton waist of the actual mixed marked group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource

section Geometric
variable {R : CofiniteSurfaceGroup} (Γ : SurfaceGroup) (a : PSLAxis R.val) (D : CutSides a)
  (b : PSLAxis Γ) (f : Deck R.val ≃* Deck Γ)

local notation "A" => (fun _ : Fin 1 => a)
local notation "B" => (fun _ : Fin 1 => b)

/-- The actual mixed representation carries both original dividing
stabilizers and every original HNN transporter to the same physical
singleton wall, with their full original group elements. -/
theorem original_geometric_single_waist_transports_shore_stabilizers
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hDeck : b.deck = f a.deck)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (a : Deck R.val) (z : ℍ), F ((a : PSL2) • z) = (f a : PSL2) • F z) :
    ∃ u v : Vertex Γ B,
      u ≠ v ∧ range b.axis ⊆ frontier (CutTree.componentRegion Γ B u) ∧
      range b.axis ⊆ frontier (CutTree.componentRegion Γ B v) ∧
      (∀ g : Deck R.val, f g ∈ CutTree.componentStabilizer Γ B u ↔
        g ∈ FN.componentStabilizer a D.left) ∧
      (∀ g : Deck R.val, f g ∈ CutTree.componentStabilizer Γ B v ↔
        g ∈ FN.componentStabilizer a D.right) ∧
      ∀ g : Deck R.val, componentAction Γ B (f g) u = v ↔
        (fun z : ℍ => (g : PSL2) • z) '' FN.componentRegion a D.left = FN.componentRegion a D.right := by
  have hSimple₀ : IsSimpleCut R.val A := ⟨fun _ => ha,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hSimple₁ : IsSimpleCut Γ B := ⟨fun _ => hb,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hD : ∀ i : Fin 1, (B i).deck = f ((A i).deck) := fun _ => hDeck
  obtain ⟨E,hE,hWalls⟩ := exists_original_transported_chamber_equiv R.val Γ A B hSimple₀ hSimple₁
    0 f hD R.property.2 F hF hAct
  let C := actualSingleCutComponentEquiv R.val a
  let m := C D.left
  let n := C D.right
  obtain ⟨_,hAdj,_,_,_,_,_⟩ := actual_single_cuff_tree_readout R.val a D ha
  let W := orderedLiftedWall R.val A 0 1
  have hL : W.val = range a.axis := by
    change (fun z : ℍ => ((1 : Deck R.val) : PSL2) • z) '' range a.axis = _
    simp only [Subgroup.coe_one,one_smul,image_id']
  have hW : ((originalTransportedWallEquiv R.val Γ A B hSimple₀ hSimple₁ f hD) W).val = range b.axis := by
    change ((originalTransportedWallEquiv R.val Γ A B hSimple₀ hSimple₁ f hD)
      (orderedLiftedWall R.val A 0 1)).val = _
    rw [originalTransportedWallEquiv_ordered,map_one]
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range b.axis = _
    simp only [Subgroup.coe_one,one_smul,image_id']
  have hU : W.val ⊆ frontier (CutTree.componentRegion R.val A m) := by
    rw [hL,actualSingleCutComponentEquiv_region R.val a D.left]
    exact D.leftFrontier
  have hV : W.val ⊆ frontier (CutTree.componentRegion R.val A n) := by
    rw [hL,actualSingleCutComponentEquiv_region R.val a D.right]
    exact D.rightFrontier
  have hU' := (hWalls m W).mp hU
  have hV' := (hWalls n W).mp hV
  rw [hW] at hU' hV'
  have hMem (c : CutComponent a) (g : Deck R.val) :
      f g ∈ CutTree.componentStabilizer Γ B (E (C c)) ↔ g ∈ FN.componentStabilizer a c := by
    rw [←actualSingleCutComponentEquiv_stabilizer R.val a c,mem_componentStabilizer_iff Γ B,←hE]
    change E (componentAction R.val A g (C c)) = E (C c) ↔ componentAction R.val A g (C c) = C c
    exact E.injective.eq_iff
  refine ⟨E m,E n,fun he => hAdj.1 (E.injective he),hU',hV',hMem D.left,hMem D.right,fun g => ?_⟩
  rw [←hE,E.injective.eq_iff,←(componentRegion_injective R.val A).eq_iff,componentRegion_move,
    actualSingleCutComponentEquiv_region R.val a D.left,actualSingleCutComponentEquiv_region R.val a D.right]

end Geometric

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (rho : BorderedWP.MarkedRepresentation P L) (a : PSLAxis R.val) (D : CutSides a)
  (b : PSLAxis (BorderedWP.markedImage rho))

local notation "Γ" => BorderedWP.markedImage rho
local notation "B" => (fun _ : Fin 1 => b)
local notation "f" => markedReferenceDeckEquiv rho

/-- Apply the original geometric shore comparison to the literal
faithful holonomy of the mixed marked representation. -/
theorem original_marked_single_waist_transports_shore_stabilizers
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hDeck : b.deck = f a.deck) :
    ∃ u v : Vertex Γ B,
      u ≠ v ∧ range b.axis ⊆ frontier (CutTree.componentRegion Γ B u) ∧
      range b.axis ⊆ frontier (CutTree.componentRegion Γ B v) ∧
      (∀ g : Deck R.val, f g ∈ CutTree.componentStabilizer Γ B u ↔
        g ∈ FN.componentStabilizer a D.left) ∧
      (∀ g : Deck R.val, f g ∈ CutTree.componentStabilizer Γ B v ↔
        g ∈ FN.componentStabilizer a D.right) ∧
      ∀ g : Deck R.val, componentAction Γ B (f g) u = v ↔
        (fun z : ℍ => (g : PSL2) • z) '' FN.componentRegion a D.left = FN.componentRegion a D.right := by
  obtain ⟨F,hF,hAct⟩ := rho.property.marking
  exact original_geometric_single_waist_transports_shore_stabilizers Γ a D b f ha hb hDeck F hF hAct

#print axioms original_geometric_single_waist_transports_shore_stabilizers
#print axioms original_marked_single_waist_transports_shore_stabilizers

end WP.V5.BoundaryRelabelProposal
