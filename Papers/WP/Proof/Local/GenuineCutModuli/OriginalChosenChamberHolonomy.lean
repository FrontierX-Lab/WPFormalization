import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeGenusBetween
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective

/-! The same original ambient marking restricts to the exact PSL2
groups of the two chosen native chamber lifts. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.DisjointCarriers WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut (pieceGroup pieceGroup_le)

section Piece

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (U : Finset (Classes.Primitive l.group)) (z : ℍ)

/-- The literal matrix piece subgroup represents the exact PSL2 deck group
of the same chosen native chamber. -/
def nativeChosenPieceDeckEquiv : pieceGroup l.group U z ≃* Deck (cutSurface Γ l U z) :=
  (MulEquiv.subgroupCongr (cutLift_group Γ l U z).symm).trans (cutLift Γ l U z).equivalence

/-- The two real representations project to the same ambient PSL2
element, with their actual subgroup inclusions. -/
theorem nativeChosenPieceDeckEquiv_coe (e : pieceGroup l.group U z) :
    (nativeChosenPieceDeckEquiv Γ l U z e : PSL2) =
      (l.equivalence ⟨e.val,pieceGroup_le l.group U z e.property⟩ : PSL2) := by
  change ((cutLift Γ l U z).equivalence ((MulEquiv.subgroupCongr (cutLift_group Γ l U z).symm) e) : PSL2) = _
  rw [← (cutLift Γ l U z).projects, ← l.projects]
  rfl

end Piece

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)
  (f : Deck Γ ≃* Deck Λ) (E : Vertex Γ a ≃ Vertex Λ b)
  (hE : ∀ (g : Deck Γ) (c : Vertex Γ a), E (componentAction Γ a g c) = componentAction Λ b (f g) (E c))
  (l : SL2Lift (Deck Γ)) (k : SL2Lift (Deck Λ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]

local notation "U" => orderedCut l.group (prescribedNativeTuple Γ l a)
local notation "V" => orderedCut k.group (prescribedNativeTuple Λ k b)
local notation "T" => originalTransportedNativeVertexEquiv Γ Λ a b ha hb f E hE l k

/-- The exact chosen target chamber holonomy differs from the marked
reference restriction by one original ambient deck conjugation. -/
theorem exists_original_transported_chamber_psl_decks
    (G : ℍ ≃ₜ ℍ) (hG : ∀ (g : Deck Γ) (p : ℍ), G ((g : PSL2) • p) = (f g : PSL2) • G p)
    (v : Components l.group U) :
    let z := lift l.group U v
    let w := lift k.group V ((T) v)
    ∃ (d : Deck Λ)
      (J : Deck (cutSurface Γ l U z) ≃* Deck (cutSurface Λ k V w)),
      ∀ e : pieceGroup l.group U z,
        (J (nativeChosenPieceDeckEquiv Γ l U z e) : PSL2) =
          ((d * f (l.equivalence ⟨e.val,pieceGroup_le l.group U z e.property⟩) * d⁻¹ : Deck Λ) : PSL2) := by
  let z := lift l.group U v
  let w := lift k.group V ((T) v)
  let A := nativeChosenPieceDeckEquiv Γ l U z
  let B := nativeChosenPieceDeckEquiv Λ k V w
  obtain ⟨d,L,hL,_⟩ := exists_originalTransportedNativeVertexEquiv_chosen_piece_lifts Γ Λ a b ha hb f E hE l k G hG v
  refine ⟨d,A.symm.trans (L.trans B),fun e => ?_⟩
  change (B (L (A.symm (A e))) : PSL2) = _
  rw [A.symm_apply_apply,nativeChosenPieceDeckEquiv_coe,hL e]

end WP.V5.Local.CutTree
