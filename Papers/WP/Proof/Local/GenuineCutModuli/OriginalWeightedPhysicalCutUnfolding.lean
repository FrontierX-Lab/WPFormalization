import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceActualObservable
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCutWeight

/-! The original bounded geometric observable unfolds against a normalized
weight of the actual oriented stabilizer on the marked parent space. -/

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
local instance weightedObservableDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (L[X]).group := source_lift_discrete (A.model g n X).surface (L[X])
local instance weightedObservableFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (L[X]).group ℍ := source_lift_free (A.model g n X).surface (L[X])
local instance weightedObservableAction : MulAction K (MarkedClass P) := (S).markingAction.action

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
local notation "π" => markedToReferenceOrderedCutCover S b
local notation "T" => referenceOrderedOrientedStabilizer M a
local notation "μ" => markedFNMeasure (S).fn

/-- The bounded original child observable has its exact marked-space
integral with the original oriented weight and literal finite index. -/
theorem original_weighted_physical_cut_unfolding_of_child_map
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r) (changeShape : (D₀).Isomorphism D)
    (st : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c))
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) (fun X => β X) W₀ hg)
    (W : ℝ)
    (F : ∀ p : Actual[D,β,W], PieceTuple (G := G) D (actualLengths A hc β D W p).val)
    (hF : PointwiseReindexedFamily A hc β D W W₀ Slices st F)
    (ψ : CutModuli (W0 := W₀) (D := D) Slices st → ℝ≥0∞)
    (hψ : Measurable ψ) (hInv : InvariantObservable W₀ Slices D st ψ)
    (U : MarkedClass P → MarkedParameters W₀ D st) (hU : Measurable U)
    (hWindow : OriginalMarkedWindowChildMap A hc W₀ Slices hg β D st a U) :
    ∃ w : MarkedClass P → ℝ≥0∞,
      Measurable w ∧ (∀ x, (∑' k : T, w (k • x)) = 1) ∧
      Measurable (trueShapeSum A hc β D W W₀ Slices st F ψ) ∧
      (∫⁻ X, trueShapeSum A hc β D W W₀ Slices st F ψ X ∂G.wpMeasure g n (fun _ => 0)) =
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          ∫⁻ x in {x | ∀ i, originalCompleteMarkedLength (b i) x ≤ W},
            ψ (markedParametersToCutModuli W₀ Slices D st (U x)) * w x ∂μ := by
  obtain ⟨V,hV,hRead,hMeas,hInt⟩ :=
    original_reference_actual_observable_unfolding_of_child_map A hc W₀ Slices hg l a ha β D changeShape st
      hLabels W F hF ψ hψ hInv U hU hWindow
  obtain ⟨w,hw,hOrbit,hWeight⟩ := exists_original_oriented_cut_weight W₀ S l a ha D changeShape
  let E : Set (ReferenceOrderedCutCover S b) := {z | ∀ i, originalReferenceOrderedCutLengths S b z i ≤ W}
  have hE : MeasurableSet E := by
    have hInter : E = ⋂ i, {z | originalReferenceOrderedCutLengths S b z i ≤ W} := by
      ext z
      simp only [E,mem_ofPred_eq,mem_iInter]
    rw [hInter]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((measurable_pi_apply i).comp (measurable_originalReferenceOrderedCutLengths S b)) measurable_const
  have hPre : π ⁻¹' E = {x | ∀ i, originalCompleteMarkedLength (b i) x ≤ W} := by
    ext x
    change (∀ i,originalReferenceOrderedCutLengths S b (π x) i ≤ W) ↔ _
    simp only [originalReferenceOrderedCutLengths_marked,mem_ofPred_eq]
  refine ⟨w,hw,hOrbit,hMeas,?_⟩
  have hInt' : (∫⁻ X, trueShapeSum A hc β D W W₀ Slices st F ψ X
      ∂G.wpMeasure g n (fun _ => 0)) = ∫⁻ z in E, V z ∂referenceOrderedCutWP S b := hInt
  rw [hInt',← lintegral_indicator hE,
    hWeight (E.indicator V) (hV.indicator hE),←hPre,← lintegral_indicator
      (hE.preimage (measurable_markedToReferenceOrderedCutCover S b))]
  congr 1
  apply lintegral_congr
  intro x
  by_cases hx : π x ∈ E
  · have hπ : x ∈ π ⁻¹' E := hx
    rw [indicator_of_mem hx,indicator_of_mem hπ,hRead]
  · have hπ : x ∉ π ⁻¹' E := hx
    rw [indicator_of_notMem hx,indicator_of_notMem hπ,zero_mul]

/-- The bounded original child observable has its exact marked-space
integral with the original oriented weight and literal finite index. -/
theorem exists_original_weighted_physical_cut_unfolding
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r) (changeShape : (D₀).Isomorphism D)
    (st : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c))
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) (fun X => β X) W₀ hg)
    (W : ℝ)
    (F : ∀ p : Actual[D,β,W], PieceTuple (G := G) D (actualLengths A hc β D W p).val)
    (hF : PointwiseReindexedFamily A hc β D W W₀ Slices st F)
    (ψ : CutModuli (W0 := W₀) (D := D) Slices st → ℝ≥0∞)
    (hψ : Measurable ψ) (hInv : InvariantObservable W₀ Slices D st ψ) :
    ∃ (U : MarkedClass P → MarkedParameters W₀ D st) (w : MarkedClass P → ℝ≥0∞),
      Measurable U ∧ Measurable w ∧ (∀ x, (∑' k : T, w (k • x)) = 1) ∧
      Measurable (trueShapeSum A hc β D W W₀ Slices st F ψ) ∧
      (∫⁻ X, trueShapeSum A hc β D W W₀ Slices st F ψ X ∂G.wpMeasure g n (fun _ => 0)) =
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          ∫⁻ x in {x | ∀ i, originalCompleteMarkedLength (b i) x ≤ W},
            ψ (markedParametersToCutModuli W₀ Slices D st (U x)) * w x ∂μ := by
  obtain ⟨U,hU,hWindow⟩ := exists_original_marked_window_child_readout A hc W₀ Slices hg l a ha β D changeShape st hLabels
  obtain ⟨w,hw,hOrbit,hMeas,hInt⟩ := original_weighted_physical_cut_unfolding_of_child_map A hc W₀ Slices hg
    l a ha β D changeShape st hLabels W F hF ψ hψ hInv U hU hWindow
  exact ⟨U,w,hU,hw,hOrbit,hMeas,hInt⟩

end WP.V5.GenuineChildCut
