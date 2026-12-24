import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientCutDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.External.MulticurveCutIsomorphism
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceTupleOrbitCompleteness

/-! Every genuine original window of the prescribed descriptor pulls
back to its reference marking-class orbit under the same fixed marking. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 420000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)
local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "L" X => chosenSourceLift (A.model g n X).surface
local instance ambientBackwardDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  source_lift_discrete (A.model g n X).surface (L X)
local instance ambientBackwardFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  source_lift_free (A.model g n X).surface (L X)

variable (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n (X)
local notation "Λ" => SB.group g n hg (X)
local notation "m" => L (X)
local notation "Q" => ((S).sourceCusps (X)).peripheral

/-- Every actual source window straightens back to the same original
reference deck words with their exact marked lengths and cut descriptor. -/
theorem original_ambient_window_pullback_in_fixed_marking
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (f : Deck R ≃* Deck Λ) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hPhysical : ∀ d : Deck R, physicalLength (f d : PSL2) = physicalLength (ρ.val.hom d))
    (hAct : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
    (hAx : ∀ d : Deck R, IsAxial (f d : PSL2) ↔ IsAxial (d : PSL2))
    (hPeripheral : ∀ j : Fin n, ∃ d : Deck Λ, f ((P).generator j) = (MulAut.conj d) ((Q).generator j))
    {W : ℝ} (ω : Window B r W) :
    ∃ (c : Fin r → PSLAxis R) (hc₀ : IsSimpleCut R c),
      (∀ i, originalAmbientWindowReferenceWords B (hc g n X) (SB.regularity g n hg X) (m) f ω i =
          referenceWordClass (c i).deck) ∧
      (∀ i, originalMarkedWordLength ρ
        (originalAmbientWindowReferenceWords B (hc g n X) (SB.regularity g n hg X) (m) f ω i) =
          (B).curves.length (ω.val i)) ∧
      let η := prescribedNativeTuple R l c
      let hη := prescribedNativeTuple_simple_disjoint R l c hc₀
      Nonempty ((cutData l.group η hη.1 hη.2.1 hη.2.2 (actual_reference_native_finite_area (S).reference l)
        (peripheralCuspClassEquiv R l P)).Isomorphism (descriptor B (hc g n X) (m) (β X) ω)) := by
  let κ := nativeTuple B (hc g n (X)) (m) ω
  let b := nativeReferencePSLAxis Λ (m) ∘ κ
  have hb : IsSimpleCut Λ b := nativeReferencePSLAxes_simple Λ (m) κ
    (nativeTuple_simple B (hc g n (X)) (m) ω) (nativeTuple_disjoint B (hc g n (X)) (m) ω)
  have hInv (d : Deck Λ) (w : ℍ) : F.symm ((d : PSL2) • w) = (f.symm d : PSL2) • F.symm w := by
    apply F.injective
    rw [F.apply_symm_apply,hAct,f.apply_symm_apply,F.apply_symm_apply]
  have hAx' (i : Fin r) : IsAxial (f.symm (b i).deck : PSL2) := by
    apply (hAx (f.symm (b i).deck)).mp
    rw [f.apply_symm_apply]
    exact ⟨(b i).axis,(b i).isometry,(b i).period,(b i).period_pos,(b i).translates⟩
  obtain ⟨c,hWord,hc₀⟩ := exists_geometrically_transported_simple_axes Λ R b hb f.symm F.symm hInv hAx'
  have hCWord (i : Fin r) : (b i).deck = f (c i).deck := by rw [hWord,f.apply_symm_apply]
  have hW (i : Fin r) : originalAmbientWindowReferenceWords B (hc g n (X)) (SB.regularity g n hg (X)) (m) f ω i =
      referenceWordClass (c i).deck := by
    change referenceWordClass (f.symm (b i).deck) = referenceWordClass (c i).deck
    rw [hWord]
  obtain ⟨hIso⟩ := nonempty_original_ambient_native_descriptor_isomorphism A hc W₀ hg (X) β hLabels
    l c hc₀ b hb f hCWord F hF hAct hPeripheral
  have hTuple := (prescribedNativeTuple_nativeReferencePSLAxis Λ (m) κ).symm
  have hDesc := original_ambient_descriptor_eq_of_nativeTuple A hc hg (X) β ω b hb hTuple
  refine ⟨c,hc₀,hW,?_,?_⟩
  · intro i
    let d : Deck R := (c i).deck
    have hp : (b i).period = physicalLength ((b i).deck : PSL2) :=
      psl_period_eq_translationLength ((b i).deck : PSL2) (b i).axis (b i).isometry (b i).period (b i).period_pos (b i).translates
    have hDeck : ((b i).deck : PSL2) = (f d : PSL2) := congrArg (fun a₀ : Deck Λ => (a₀ : PSL2)) (hCWord i)
    have hLen : physicalLength (f d : PSL2) = physicalLength (ρ.val.hom d) :=
      hPhysical d
    have hClassLen : originalMarkedWordLength ρ (originalAmbientWindowReferenceWords B (hc g n X)
        (SB.regularity g n hg X) (m) f ω i) = physicalLength (ρ.val.hom d) :=
      congrArg (originalMarkedWordLength ρ) (hW i)
    exact hClassLen.trans ((hp.trans ((congrArg physicalLength hDeck).trans hLen)).symm.trans
      (primitiveEquiv_length (B).surface (hc g n (X)) (B).curves (m) (ω.val i)))
  · rw [hDesc]
    exact ⟨hIso⟩

end WP.V5.GenuineChildCut
