import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedCoverCampbell
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceActualObservable

/-! Re-read one and the same tuple after any element of its ordered stabilizer. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreMarking
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "K" => MappingClass P M
local notation "L[" X "]" => chosenSourceLift (A.model g n X).surface
local instance fixedWordDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (L[X]).group := source_lift_discrete (A.model g n X).surface (L[X])
local instance fixedWordFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (L[X]).group ℍ := source_lift_free (A.model g n X).surface (L[X])
local instance fixedWordAction : MulAction K (MarkedClass P) :=
  (S).markingAction.action

variable (a : Fin r → PSLAxis (W₀.typeData g n hg).reference.val)
  (ha : IsSimpleCut (W₀.typeData g n hg).reference.val a)

local notation "b" => fun i : Fin r => (a i).deck
local notation "words" => fun i : Fin r => referenceWordClass (a i).deck
local notation "J" => referenceOrderedTupleStabilizer M b

local notation "Actual[" D "," β "," W "]" => ActualPoint A hc β (D) W
local notation "B[" X "]" => A.model g n X
local notation "Λ[" X "]" => SB.group g n hg X
local notation "read[" X "," d "," ω "]" => originalAmbientWindowReferenceWords (B[X])
  (hc g n X) (SB.regularity g n hg X) (L[X]) d ω

set_option maxHeartbeats 1800000 in
-- The axes can be reordered in the universal cover while their original tuple stays fixed.
include ha in
theorem original_tuple_remark
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass (L[X]).group)
    (D : MulticurveCutData n r) (W : ℝ) (p : Actual[D,β,W])
    (U : OriginalMarkedWindowTransport A hc W₀ hg β D W p a)
    (hU : (S).moduli (FN.toUnmarkedClass U.marked) = p.1) (j : J) :
    ∃ V : OriginalMarkedWindowTransport A hc W₀ hg β D W p a,
      FN.toMarkedClass V.marked = j.val • FN.toMarkedClass U.marked := by
  have hAtOrbit (W' : ℝ) (p : Actual[D,β,W'])
      (ρ : @FN.MarkedRepresentation (S).reference n (P))
      (hX : (S).moduli (FN.toUnmarkedClass ρ) = p.1)
      (Q : PSL2) (d : Deck R ≃* Deck (Λ[p.1])) (H₀ : ℍ ≃ₜ ℍ)
      (hOrient : IsotopicToIdentity H₀)
      (hRead : ∀ e, (d e : PSL2) = Q * ρ.val.hom e * Q⁻¹)
      (hAct : ∀ (e : Deck R) (z : ℍ), H₀ ((e : PSL2) • z) = (d e : PSL2) • H₀ z)
      (hPeriph : ∀ j, ∃ e : Deck (Λ[p.1]),
        d ((P).generator j) = e * ((S).sourceCusps p.1).peripheral.generator j * e⁻¹)
      (k : K) (hk : read[p.1,d,p.2.val] = k • words) :
      ∃ U : OriginalMarkedWindowTransport A hc W₀ hg β D W' p a,
        FN.toMarkedClass U.marked = k⁻¹ • FN.toMarkedClass ρ := by
    obtain ⟨e,he⟩ := Quotient.exists_rep k
    have he' : mappingClassOf P M e = k := he
    have hBound (i : Fin r) : originalMarkedWordLength ρ
        (mappingClassOf P M e • referenceWordClass (a i).deck) ≤ W' := by
      have hWord : read[p.1,d,p.2.val] i = k • referenceWordClass (a i).deck := congrFun hk i
      rw [he', ← hWord, original_ambient_window_word_length A hc W₀ hg p.1 ρ d Q hRead]
      exact p.2.val.property.2.2.2 i
    obtain ⟨ρ',H',a',ha',ω,hMove,_,hOrient',hRead',hAct',hPeriph',hAxes,hTuple,_,hWords⟩ :=
      exists_original_ambient_ordered_window_of_inverse_marking A hc W₀ hg p.1 ρ hX Q d H₀ hOrient
        hRead hAct hPeriph a ha e hBound
    have hEq : ω = p.2.val := by
      apply originalAmbientWindowReferenceWords_injective (B[p.1]) (hc g n p.1)
        (SB.regularity g n hg p.1) (L[p.1]) d
      rw [hWords,hk,he']
      rfl
    subst ω
    rw [he'] at hMove
    let transport : OriginalMarkedWindowTransport A hc W₀ hg β D W' p a :=
      ⟨a',ha',hTuple,Q,e.val.trans d,H',hOrient',hAct',hAxes,hPeriph',ρ',hRead'⟩
    exact ⟨transport,hMove⟩
  have hWords : read[p.1,U.deckEquiv,p.2.val] = words := by
    rw [original_ambient_window_reference_words_of_axes A hc W₀ hg p.1 U.deckEquiv
      U.axes p.2.val U.native]
    funext i
    rw [U.word,U.deckEquiv.symm_apply_apply]
  have hFix : (j.val⁻¹ : K) • words = words := (J).inv_mem j.property
  obtain ⟨V,hV⟩ := hAtOrbit W p U.marked hU U.conjugator U.deckEquiv U.planeMap U.isotopic
    U.holonomy U.equivariant U.peripheral j.val⁻¹ (hWords.trans hFix.symm)
  exact ⟨V,by simpa only [inv_inv] using hV⟩

end WP.V5.GenuineChildCut
