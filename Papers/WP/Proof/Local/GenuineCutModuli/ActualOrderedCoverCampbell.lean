import Papers.WP.Proof.Local.GenuineCutModuli.ActualFullAmbientFibre
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceActualObservable

/-! Unfold all actual ordered tuples on the cover, keeping every incidence and multiplicity. -/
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
local instance fullOrbitDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (L[X]).group := source_lift_discrete (A.model g n X).surface (L[X])
local instance fullOrbitFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (L[X]).group ℍ := source_lift_free (A.model g n X).surface (L[X])
local instance fullOrbitAction : MulAction K (MarkedClass P) :=
  (S).markingAction.action

variable (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
  [referenceDiscrete : DiscreteTopology l.group] [referenceFree : IsCancelSMul l.group ℍ]
  (a : Fin r → PSLAxis (W₀.typeData g n hg).reference.val)
  (ha : IsSimpleCut (W₀.typeData g n hg).reference.val a)

local notation "D₀" => cutData l.group (prescribedNativeTuple R l a)
  (prescribedNativeTuple_simple_disjoint R l a ha).1
  (prescribedNativeTuple_simple_disjoint R l a ha).2.1
  (prescribedNativeTuple_simple_disjoint R l a ha).2.2
  (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)


local notation "b" => fun i : Fin r => (a i).deck
local notation "words" => fun i : Fin r => referenceWordClass (a i).deck
local notation "J" => referenceOrderedTupleStabilizer M b

local notation "Actual[" D "," β "," W "]" => ActualPoint A hc β (D) W
local notation "B[" X "]" => A.model g n X
local notation "Λ[" X "]" => SB.group g n hg X
local notation "read[" X "," d "," ω "]" => originalAmbientWindowReferenceWords (B[X])
  (hc g n X) (SB.regularity g n hg X) (L[X]) d ω

set_option maxHeartbeats 2100000 in
-- Use one fixed marking over each parent point, including points with finite isotropy.
theorem full_ordered_cover_campbell
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass (L[X]).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (D : MulticurveCutData n r) (hShape : (D₀).Isomorphism D)
    (Ω : ∀ X, Set (Fin r → H.Primitive g n X))
    (hIn : ∀ X, ∀ κ : Ω X, ∃ (W : ℝ) (ω : Window (B[X]) r W),
      (A.primitiveEquiv g n X).symm ∘ ω.val = κ.val ∧
      Nonempty ((descriptor (B[X]) (hc g n X) (L[X]) (β X) ω).Isomorphism D))
    (hOut : ∀ X {W} (ω : Window (B[X]) r W),
      Nonempty ((descriptor (B[X]) (hc g n X) (L[X]) (β X) ω).Isomorphism D) →
      (A.primitiveEquiv g n X).symm ∘ ω.val ∈ Ω X) :
    ∃ π : (∀ X, Ω X → ReferenceOrderedCutCover S b),
      (∀ X (κ : Ω X), ∃ (W : ℝ) (p : Actual[D,β,W])
          (U : OriginalMarkedWindowTransport A hc W₀ hg β D W p a),
        (⟨p.1,(A.primitiveEquiv g n p.1).symm ∘ p.2.val.val⟩ :
          Σ Y, Fin r → H.Primitive g n Y) = ⟨X,κ.val⟩ ∧
        π X κ = markedToReferenceOrderedCutCover S b (FN.toMarkedClass U.marked)) ∧
      ∀ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f →
        Measurable (fun X => ∑' κ : Ω X, f (π X κ)) ∧
        (∫⁻ X, ∑' κ : Ω X, f (π X κ) ∂G.wpMeasure g n (fun _ => 0)) =
          ∫⁻ z, f z ∂referenceOrderedCutWP S b := by
  classical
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
  obtain ⟨τ,_,hτ,hUnfold⟩ := referenceOrderedCutWP_lintegral S b
  let e := referenceOrderedTupleOrbitEquiv M b
  have hEach (X : G.Moduli g n (fun _ => 0)) :
      ∃ c : Ω X ≃ K ⧸ J, ∀ κ : Ω X, ∃ (W : ℝ) (p : Actual[D,β,W])
          (U : OriginalMarkedWindowTransport A hc W₀ hg β D W p a),
        (⟨p.1,(A.primitiveEquiv g n p.1).symm ∘ p.2.val.val⟩ :
          Σ Y, Fin r → H.Primitive g n Y) = ⟨X,κ.val⟩ ∧
        FN.toMarkedClass U.marked = (c κ).out⁻¹ • τ X := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (τ X)
    have hp : FN.toMarkedClass ρ = τ X := hρ
    have hX : (S).moduli (FN.toUnmarkedClass ρ) = X := (congrArg (S).q hp).trans (hτ X)
    obtain ⟨t,d,F,E,hF,hRead,hAct,hPeriph,hWords⟩ :=
      full_ambient_reference_fibre A hc W₀ hg X l a ha β hLabels ρ hX D hShape
        (Ω X) (hIn X) (hOut X)
    refine ⟨E.trans e,?_⟩
    intro κ
    obtain ⟨W,ω,hω,hD,he,_⟩ := hWords κ
    let c := e (E κ)
    have hOrbit : (e.symm c).val = c.out • (fun i => referenceWordClass (b i)) :=
      (congrArg (MulAction.ofQuotientStabilizer K _) (Quotient.out_eq c)).symm
    have hWord : read[X,d,ω] = c.out • words := by
      rw [← he,← hOrbit]
      exact congrArg Subtype.val (e.symm_apply_apply (E κ)).symm
    obtain ⟨U,hU⟩ := hAtOrbit W ⟨X,ω,hD⟩ ρ hX t d F hF hRead hAct hPeriph c.out hWord
    exact ⟨W,⟨X,ω,hD⟩,U,congrArg (Sigma.mk X) hω,hU.trans (congrArg _ hp)⟩
  choose c hc₀ using hEach
  let z := fun (X : G.Moduli g n (fun _ => 0)) (q : K ⧸ J) =>
    markedToReferenceOrderedCutCover S b (q.out⁻¹ • τ X)
  refine ⟨fun X κ => z X (c X κ),?_,?_⟩
  · intro X κ
    obtain ⟨w,p,U,hp,hU⟩ := hc₀ X κ
    exact ⟨w,p,U,hp,congrArg (markedToReferenceOrderedCutCover S b) hU.symm⟩
  intro f hf
  have heq : (fun X => ∑' κ : Ω X, f (z X (c X κ))) =
      fun X => ∑' q : K ⧸ J, f (z X q) :=
    funext fun X => (c X).tsum_eq (fun q => f (z X q))
  rw [heq]
  exact hUnfold f hf

end WP.V5.GenuineChildCut
