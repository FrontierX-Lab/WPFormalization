import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkingAmbientBinding
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling
import Papers.WP.Proof.Critical.TrueCutRecording.CutIntegrationTarget
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp

/-! Relabelling the marked complete original parent supplies the same
full ambient group with the individual actual cusp words relabelled. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.ReindexedCut
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {g n : ℕ} (hg : WP.Stable g n)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

local instance zeroPlacementDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group :=
  source_lift_discrete (A.model g n X).surface _
local instance zeroPlacementFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ :=
  source_lift_free (A.model g n X).surface _

local notation "S" => W₀.typeData g n hg
local notation "Z" => (J.typeSource g n hg).family.zero
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral

/-- The relabelled complete representation is placed in the same full
original source, with signed peripheral words in the prescribed order. -/
theorem exists_original_zero_relabelled_ambient_placement
    (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (ρ : FN.MarkedRepresentation P) {σ : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P σ) :
    let X := (S).moduli (FN.toUnmarkedClass ρ)
    let Γ := SB.group g n hg X
    let l := chosenSourceLift (A.model g n X).surface
    let ρ₀ : BorderedWP.MarkedRepresentation P (fun _ => 0) :=
      ⟨ρ.val,((Z).admissible_iff ρ.val).mpr ρ.property⟩
    let τ := r.move P (fun _ => 0) ρ₀
    ∃ (q : PSL2) (e : Deck R ≃* Deck Γ),
      (BorderedWP.markedImage τ).val.group.map (MulAut.conj q).toMonoidHom = Deck Γ ∧
      (∀ d : Deck R, (e d : PSL2) = q * τ.val.hom d * q⁻¹) ∧
      ∀ j : Fin n, pslConjugateOrInverse (e ((P).generator j))
        (l.equivalence (cuspClassPrimitive l.group (β X (σ j))).val) := by
  intro X Γ l ρ₀ τ
  obtain ⟨q,d,_,_,hRead,_,_,hPeripheral⟩ := exists_original_ambient_deck_marking A hc W₀ hg ρ
  let e := r.deck.trans d
  have hE (b : Deck R) : (e b : PSL2) = q * τ.val.hom b * q⁻¹ := hRead (r.deck b)
  have hQ : (BorderedWP.markedImage τ).val.group.map (MulAut.conj q).toMonoidHom = Deck Γ := by
    ext x
    constructor
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      change q * τ.val.hom b * q⁻¹ ∈ Deck Γ
      rw [←hE]
      exact (e b).property
    · intro hx
      obtain ⟨b,hb⟩ := e.surjective ⟨x,hx⟩
      exact ⟨τ.val.hom b,⟨b,rfl⟩,(hE b).symm.trans (congrArg Subtype.val hb)⟩
  refine ⟨q,e,hQ,hE,fun j => ?_⟩
  let j₀ := σ j
  let Q := (S).sourceCusps X |>.peripheral
  have hR : pslConjugateOrInverse (d ((P).generator j₀)) (e ((P).generator j)) :=
    pslConjugateOrInverse_map d (r.peripheral j)
  obtain ⟨b,hb⟩ := hPeripheral j₀
  have hD : pslConjugateOrInverse (Q.generator j₀) (d ((P).generator j₀)) := ⟨b,Or.inl hb⟩
  obtain ⟨c,hc₀ | hc₀⟩ := hLabels X j₀
  · exact pslConjugate_trans (pslConjugate_symm (pslConjugate_trans hD hR))
      ⟨c,Or.inl (Subtype.ext hc₀)⟩
  · exact pslConjugate_trans (pslConjugate_symm (pslConjugate_trans hD hR))
      ⟨c,Or.inr (Subtype.ext hc₀)⟩

end WP.V5.GenuineChildCut
