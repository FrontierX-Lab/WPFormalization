import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChosenChamberHolonomy
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction

/-! The holonomy used by the original marked readout has the exact
geometric image of the matched target chamber after conjugation. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CosetUnfolding WP.V5.Stage1.DisjointCarriers WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut (pieceGroup pieceGroup_le)

variable (R : CofiniteSurfaceGroup) (Λ : SurfaceGroup) {s : ℕ}
  (a : Fin s → PSLAxis R.val) (b : Fin s → PSLAxis Λ)
  (ha : IsSimpleCut R.val a) (hb : IsSimpleCut Λ b)
  (f : Deck R.val ≃* Deck Λ) (E : Vertex R.val a ≃ Vertex Λ b)
  (hE : ∀ (g : Deck R.val) (c : Vertex R.val a), E (componentAction R.val a g c) = componentAction Λ b (f g) (E c))
  (l : SL2Lift (Deck R.val)) (k : SL2Lift (Deck Λ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]

local notation "U" => orderedCut l.group (prescribedNativeTuple R.val l a)
local notation "V" => orderedCut k.group (prescribedNativeTuple Λ k b)
local notation "T" => originalTransportedNativeVertexEquiv R.val Λ a b ha hb f E hE l k

/-- Conjugating the literal restricted ambient representation by the
chosen chart placement gives exactly the deck group of the actual
matched closed piece. It also gives the same word in that deck group. -/
theorem exists_original_placed_chamber_holonomy_with_ambient_words
    (G : ℍ ≃ₜ ℍ) (hG : ∀ (g : Deck R.val) (p : ℍ), G ((g : PSL2) • p) = (f g : PSL2) • G p)
    (v : Components l.group U)
    (ρ : WP.V5.Local.FN.Representation R) (t : PSL2)
    (hRead : ∀ g : Deck R.val, ρ.hom g = t * (f g : PSL2) * t⁻¹)
    {S : CofiniteSurfaceGroup}
    (M : Deck S.val ≃* Deck (cutSurface R.val l U (lift l.group U v))) :
    let z := lift l.group U v
    let w := lift k.group V ((T) v)
    let I := Subgroup.inclusion (subgroupPSL_le R.val (cutStabilizer R.val l U z))
    let σ := restrictMarkedHolonomy (I.comp M.toMonoidHom) ρ
    ∃ (q : PSL2) (J : Deck S.val ≃* Deck (cutSurface Λ k V w)) (d : Deck Λ),
      (∀ d, (MulAut.conj q) (σ.hom d) = (J d : PSL2)) ∧
      (∀ g, (J g : PSL2) = (d : PSL2) * (f (I (M g)) : PSL2) * (d : PSL2)⁻¹) ∧
      σ.hom.range.map (MulAut.conj q).toMonoidHom = Deck (cutSurface Λ k V w) := by
  let z := lift l.group U v
  let w := lift k.group V ((T) v)
  let I := Subgroup.inclusion (subgroupPSL_le R.val (cutStabilizer R.val l U z))
  let σ := restrictMarkedHolonomy (I.comp M.toMonoidHom) ρ
  obtain ⟨d,L,hL⟩ := exists_original_transported_chamber_psl_decks R.val Λ a b ha hb f E hE l k G hG v
  let J := M.trans L
  let q := (d : PSL2) * t⁻¹
  have hAmbient (g : Deck S.val) : (J g : PSL2) =
      (d : PSL2) * (f (I (M g)) : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨e,he⟩ := (nativeChosenPieceDeckEquiv R.val l U z).surjective (M g)
    let g₀ := l.equivalence ⟨e.val,pieceGroup_le l.group U z e.property⟩
    have hI : I (M g) = g₀ := by
      apply Subtype.ext
      change (M g : PSL2) = (g₀ : PSL2)
      rw [← he,nativeChosenPieceDeckEquiv_coe]
    change (L (M g) : PSL2) = _
    rw [hI, ← he]
    exact hL e
  have hWord (g : Deck S.val) : (MulAut.conj q) (σ.hom g) = (J g : PSL2) := by
    change q * ρ.hom (I (M g)) * q⁻¹ = _
    rw [hRead,hAmbient]
    dsimp only [q]
    group
  refine ⟨q,J,d,hWord,hAmbient,?_⟩
  ext p
  constructor
  · rintro ⟨_,⟨g,rfl⟩,hp⟩
    have he : (J g : PSL2) = p := (hWord g).symm.trans hp
    exact he ▸ (J g).property
  · intro hp
    obtain ⟨g,hg⟩ := J.surjective ⟨p,hp⟩
    exact ⟨σ.hom g,⟨g,rfl⟩,(hWord g).trans (congrArg Subtype.val hg)⟩

/-- Conjugating the literal restricted ambient representation by the
chosen chart placement gives exactly the deck group of the actual
matched closed piece. It also gives the same word in that deck group. -/
theorem exists_original_placed_chamber_holonomy
    (G : ℍ ≃ₜ ℍ) (hG : ∀ (g : Deck R.val) (p : ℍ), G ((g : PSL2) • p) = (f g : PSL2) • G p)
    (v : Components l.group U)
    (ρ : WP.V5.Local.FN.Representation R) (t : PSL2)
    (hRead : ∀ g : Deck R.val, ρ.hom g = t * (f g : PSL2) * t⁻¹)
    {S : CofiniteSurfaceGroup}
    (M : Deck S.val ≃* Deck (cutSurface R.val l U (lift l.group U v))) :
    let z := lift l.group U v
    let w := lift k.group V ((T) v)
    let I := Subgroup.inclusion (subgroupPSL_le R.val (cutStabilizer R.val l U z))
    let σ := restrictMarkedHolonomy (I.comp M.toMonoidHom) ρ
    ∃ (q : PSL2) (J : Deck S.val ≃* Deck (cutSurface Λ k V w)),
      (∀ d, (MulAut.conj q) (σ.hom d) = (J d : PSL2)) ∧
      σ.hom.range.map (MulAut.conj q).toMonoidHom = Deck (cutSurface Λ k V w) := by
  dsimp only
  obtain ⟨q,J,_,hReadout,_,hGroup⟩ :=
    exists_original_placed_chamber_holonomy_with_ambient_words R Λ a b ha hb f E hE l k
      G hG v ρ t hRead M
  exact ⟨q,J,hReadout,hGroup⟩

end WP.V5.Local.CutTree
