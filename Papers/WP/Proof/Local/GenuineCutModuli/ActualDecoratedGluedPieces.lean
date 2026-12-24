import Papers.WP.Proof.Local.GenuineCutModuli.ActualDecoratedPhysicalCutChart
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWindowChildReadoutGeneral
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceObservableUnfolding
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalWindowWordLength

/-! Physical regluing recovers the very same product WP point. -/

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
local instance decoratedChartTransportDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (L[X]).group := source_lift_discrete (A.model g n X).surface (L[X])
local instance decoratedChartTransportFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (L[X]).group ℍ := source_lift_free (A.model g n X).surface (L[X])
local instance decoratedChartTransportAction : MulAction K (MarkedClass P) :=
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

set_option maxHeartbeats 1700000 in
-- The full dependent product carries each labelled component and its marked action.
/-- The measured physical section realizes each prescribed product of
child moduli and each twist, with simultaneous labelled identification. -/
theorem decorated_chart_glue_actual_pieces
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r) (changeShape : (D₀).Isomorphism D)
    (st : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c))
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) (fun X => β X) W₀ hg)
    (chart : MarkedClass P ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D))
    (hWindow : OriginalMarkedWindowChildMap A hc W₀ Slices hg β D st a (fun p =>
      markedCutOfJointCoordinates W₀ Slices D st (chart p).1 (chart p).2.2))
    (x : PositiveLengths r) (t : Fin r → ℝ) (y : PieceTuple (G := G) D x.val) :
    ∃ (W : ℝ) (p : ActualPoint A hc β D W) (T : OriginalMarkedWindowTransport A hc W₀ hg β D W p a),
      FN.toMarkedClass T.marked = chart.symm (x,t,jointTwistCoordinates W₀ Slices D st x y) ∧
      (S).moduli (FN.toUnmarkedClass T.marked) = p.1 ∧
      ActualMarkedWindowPieceAgreement A hc W₀ Slices β D st W p ⟨x,y⟩ := by
  classical
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (chart.symm (x,t,jointTwistCoordinates W₀ Slices D st x y))
  have hr : FN.toMarkedClass ρ = chart.symm (x,t,jointTwistCoordinates W₀ Slices D st x y) := hρ
  let X := (S).moduli (FN.toUnmarkedClass ρ)
  obtain ⟨Q,d,H₀,hOrient,hRead,hAct,hAx,hPeriph⟩ :=
    exists_original_ambient_deck_marking A hc W₀ hg ρ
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
  let p : ActualPoint A hc β D W' := ⟨X,ω,⟨Eq.rec (motive := fun D' _ => D'.Isomorphism D)
    (I.symm.trans changeShape) hD.symm⟩⟩
  let T : OriginalMarkedWindowTransport A hc W₀ hg β D W' p a :=
    ⟨a',ha',hTuple,Q,d,H₀,hOrient,hAct,hAxes,hPeriph,ρ,hRead⟩
  refine ⟨W',p,T,hr,rfl,?_⟩
  have he := hWindow W' p T
  change ActualMarkedWindowPieceAgreement A hc W₀ Slices β D st W' p
    (markedParametersToCutModuli W₀ Slices D st (markedCutOfJointCoordinates W₀ Slices D st
      (chart (FN.toMarkedClass ρ)).1 (chart (FN.toMarkedClass ρ)).2.2)) at he
  rw [hr,chart.apply_symm_apply] at he
  rw [← (jointTwistCoordinates_spec W₀ Slices D st x).2 y]
  exact he

end WP.V5.GenuineChildCut
