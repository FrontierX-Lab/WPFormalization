import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWindowChildReadoutGeneral
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceObservableUnfolding
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalWindowWordLength

/-! An invariant child observable is Borel and unfolds exactly on the
original ordered cut cover for the fixed reference tuple. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1700000

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "K" => MappingClass P M
local notation "L[" X "]" => chosenSourceLift (A.model g n X).surface
local instance genuineObservableDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (L[X]).group := source_lift_discrete (A.model g n X).surface (L[X])
local instance genuineObservableFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (L[X]).group ℍ := source_lift_free (A.model g n X).surface (L[X])
local instance genuineObservableAction : MulAction K (MarkedClass P) := (S).markingAction.action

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

/-- Every nonnegative Borel invariant observable of the actual child
moduli has its precise original integral on the ordered cut cover. -/
theorem original_reference_actual_observable_unfolding_of_child_map
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r) (changeShape : (D₀).Isomorphism D)
    (st : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c))
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) (fun X => β X) W₀ hg)
    (W : ℝ)
    (F : ∀ p : Actual[D,β,W], PieceTuple (G := G) (D) (actualLengths A hc β (D) W p).val)
    (hF : PointwiseReindexedFamily A hc β (D) W W₀ Slices st F)
    (ψ : CutModuli (W0 := W₀) (D := D) Slices st → ℝ≥0∞)
    (hψ : Measurable ψ) (hInv : InvariantObservable W₀ Slices (D) st ψ)
    (U : MarkedClass P → MarkedParameters W₀ D st) (hU : Measurable U)
    (hWindow : OriginalMarkedWindowChildMap A hc W₀ Slices hg β D st a U) :
    ∃ T : ReferenceOrderedCutCover S b → ℝ≥0∞,
        Measurable T ∧
        (∀ q, T (markedToReferenceOrderedCutCover S b q) =
          ψ (markedParametersToCutModuli W₀ Slices D st (U q))) ∧
        Measurable (trueShapeSum A hc β D W W₀ Slices st F ψ) ∧
        (∫⁻ X, trueShapeSum A hc β D W W₀ Slices st F ψ X ∂G.wpMeasure g n (fun _ => 0)) =
          ∫⁻ z in {z | ∀ i, originalReferenceOrderedCutLengths S b z i ≤ W},
            T z ∂referenceOrderedCutWP S b := by
  classical
  let V (p : MarkedClass P) := markedParametersToCutModuli W₀ Slices (D) st (U p)
  let T₀ : MarkedClass P → ℝ≥0∞ := ψ ∘ V
  have hT₀ : Measurable T₀ := hψ.comp ((measurable_markedParametersToCutModuli W₀ Slices (D) st).comp hU)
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
      let V' := V (k⁻¹ • FN.toMarkedClass ρ)
      ∃ hx : V'.1 = actualLengths A hc β (D) W' p,
        ∃ I : (actualDescriptor A hc β (D) W' p).Isomorphism (D),
          ∀ c, ReindexedPieceIdentification A hc β (D) W' W₀ Slices st p I c
            ((hx ▸ V'.2) (I.vertexEquiv c)) := by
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
    have h := hWindow W' p transport
    unfold ActualMarkedWindowPieceAgreement at h
    change ∃ hx : (V (FN.toMarkedClass ρ')).1 = actualLengths A hc β (D) W' p, _ at h
    rwa [hMove] at h
  have hNormalize {W' : ℝ} (p : Actual[D,β,W'])
      (T : CutModuli (W0 := W₀) (D := D) Slices st)
      (hx : T.1 = actualLengths A hc β (D) W' p) :
      T = ⟨actualLengths A hc β (D) W' p, hx ▸ T.2⟩ := by
    obtain ⟨length,pieces⟩ := T
    change length = actualLengths A hc β D W' p at hx
    subst length
    rfl
  have hStabilizer (j : J) (x : MarkedClass P) : T₀ (j.val • x) = T₀ x := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
    have hρ' : FN.toMarkedClass ρ = x := hρ
    rw [← hρ']
    let X := (S).moduli (FN.toUnmarkedClass ρ)
    obtain ⟨Q,d,H₀,hOrient,hRead,hAct,hAx,hPeriph⟩ := exists_original_ambient_deck_marking A hc W₀ hg ρ
    let W' := ∑ i : Fin r, |physicalLength (ρ.val.hom (a i).deck)|
    have hBound (i : Fin r) : physicalLength (ρ.val.hom (a i).deck) ≤ W' :=
      (le_abs_self _).trans (Finset.single_le_sum
        (f := fun j : Fin r => |physicalLength (ρ.val.hom (a j).deck)|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    have hMetric (e : Deck R) : physicalLength (d e : PSL2) = physicalLength (ρ.val.hom e) := by
      rw [hRead, physicalLength_conjugate]
    obtain ⟨a',ha',ω,hAxes,hTuple,_⟩ := exists_original_ambient_fixed_reference_window A hc W₀ hg X ρ
      a ha d H₀ hAct hAx hMetric hBound
    obtain ⟨I⟩ := nonempty_original_ambient_native_descriptor_isomorphism A hc W₀ hg X β hLabels
      l a ha a' ha' d hAxes H₀ hOrient hAct hPeriph
    have hD := original_ambient_descriptor_eq_of_nativeTuple A hc hg X β ω a' ha' hTuple
    let p : Actual[D,β,W'] := ⟨X,ω,⟨Eq.rec (motive := fun D' _ => D'.Isomorphism D)
      (I.symm.trans changeShape) hD.symm⟩⟩
    have hWords : read[p.1,d,p.2.val] = words := by
      change read[X,d,ω] = words
      rw [original_ambient_window_reference_words_of_axes A hc W₀ hg X d a' ω hTuple]
      funext i
      rw [hAxes, d.symm_apply_apply]
    have hFix : (j.val⁻¹ : K) • words = words := (J).inv_mem j.property
    obtain ⟨hx,I₀,hI₀⟩ := hAtOrbit W' p ρ rfl Q d H₀ hOrient hRead hAct hPeriph 1 (by simpa using hWords)
    obtain ⟨hy,I₁,hI₁⟩ := hAtOrbit W' p ρ rfl Q d H₀ hOrient hRead hAct hPeriph j.val⁻¹
      (hWords.trans hFix.symm)
    have hp := physicalRelabel_of_identified_piece_points A hc W₀ Slices hg (D) W' β st p
      (hy ▸ (V (j.val⁻¹⁻¹ • FN.toMarkedClass ρ)).2)
      (hx ▸ (V ((1 : K)⁻¹ • FN.toMarkedClass ρ)).2) ⟨I₁,hI₁⟩ ⟨I₀,hI₀⟩
    have hPoint : ψ (V (j.val⁻¹⁻¹ • FN.toMarkedClass ρ)) =
        ψ (V ((1 : K)⁻¹ • FN.toMarkedClass ρ)) := by
      rw [hNormalize p _ hy,hNormalize p _ hx]
      exact hInv _ _ hp
    change ψ (V (j.val • FN.toMarkedClass ρ)) = ψ (V (FN.toMarkedClass ρ))
    simpa only [inv_inv,inv_one,one_smul] using hPoint
  let T := referenceOrderedCutLift S b T₀ hStabilizer
  refine ⟨T,measurable_referenceOrderedCutLift S b T₀ hStabilizer hT₀,fun _ => rfl,?_⟩
  apply original_reference_shape_observable_integral_of_descriptor A hc W₀ hg Slices l a ha β hLabels D changeShape st W F ψ T₀ hT₀ hStabilizer
  intro X ρ hX Q d H₀ hOrient hRead hAct hPeriph p hp k hWord
  cases hp
  obtain ⟨hx,I,hI⟩ := hAtOrbit W p ρ hX Q d H₀ hOrient hRead hAct hPeriph k hWord
  have hRel := physicalRelabel_of_identified_piece_points A hc W₀ Slices hg (D) W β st p (F p)
    (hx ▸ (V (k⁻¹ • FN.toMarkedClass ρ)).2) (hF p) ⟨I,hI⟩
  change ψ (decode A hc β (D) W W₀ Slices st F p) = ψ (V (k⁻¹ • FN.toMarkedClass ρ))
  rw [hNormalize p _ hx]
  exact hInv _ _ hRel

/-- Every nonnegative Borel invariant observable of the actual child
moduli has its precise original integral on the ordered cut cover. -/
theorem exists_original_reference_actual_observable_unfolding
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r) (changeShape : (D₀).Isomorphism D)
    (st : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c))
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) (fun X => β X) W₀ hg)
    (W : ℝ)
    (F : ∀ p : Actual[D,β,W], PieceTuple (G := G) (D) (actualLengths A hc β (D) W p).val)
    (hF : PointwiseReindexedFamily A hc β (D) W W₀ Slices st F)
    (ψ : CutModuli (W0 := W₀) (D := D) Slices st → ℝ≥0∞)
    (hψ : Measurable ψ) (hInv : InvariantObservable W₀ Slices (D) st ψ) :
    ∃ U : MarkedClass P → MarkedParameters W₀ D st, Measurable U ∧
      ∃ T : ReferenceOrderedCutCover S b → ℝ≥0∞,
        Measurable T ∧
        (∀ q, T (markedToReferenceOrderedCutCover S b q) =
          ψ (markedParametersToCutModuli W₀ Slices D st (U q))) ∧
        Measurable (trueShapeSum A hc β D W W₀ Slices st F ψ) ∧
        (∫⁻ X, trueShapeSum A hc β D W W₀ Slices st F ψ X ∂G.wpMeasure g n (fun _ => 0)) =
          ∫⁻ z in {z | ∀ i, originalReferenceOrderedCutLengths S b z i ≤ W},
            T z ∂referenceOrderedCutWP S b := by
  obtain ⟨U,hU,hWindow⟩ := exists_original_marked_window_child_readout A hc W₀ Slices hg l a ha β D changeShape st hLabels
  exact ⟨U,hU,original_reference_actual_observable_unfolding_of_child_map A hc W₀ Slices hg l a ha β D changeShape st
    hLabels W F hF ψ hψ hInv U hU hWindow⟩

#print axioms exists_original_reference_actual_observable_unfolding

end WP.V5.GenuineChildCut
