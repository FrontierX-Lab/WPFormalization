import Papers.WP.Proof.Local.GenuineCutModuli.ActualOriginalRemark
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceActualObservable

/-! Descent for physical tests through the ordered stabilizer, with all origins retained. -/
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
local instance originalTestDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (L[X]).group := source_lift_discrete (A.model g n X).surface (L[X])
local instance originalTestFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (L[X]).group ℍ := source_lift_free (A.model g n X).surface (L[X])
local instance originalTestAction : MulAction K (MarkedClass P) :=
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

set_option maxHeartbeats 1500000 in
-- Read a physical test in every representative of the same ordered tuple.
include ha in
theorem original_star_test_descends
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass (L[X]).group)
    (D : MulticurveCutData n r)
    (cp : MarkedClass P → ℝ≥0∞) (hM : Measurable cp)
    (value : ∀ w : ℝ, Actual[D,β,w] → ℝ≥0∞)
    (hU : ∀ z, ∃ (w : ℝ) (p : Actual[D,β,w])
        (U : OriginalMarkedWindowTransport A hc W₀ hg β D w p a),
      FN.toMarkedClass U.marked = z ∧ p.1 = (S).q z ∧ cp z = value w p)
    (hInv : ∀ {w v : ℝ} (p : Actual[D,β,w]) (q : Actual[D,β,v])
        (U : OriginalMarkedWindowTransport A hc W₀ hg β D w p a)
        (V : OriginalMarkedWindowTransport A hc W₀ hg β D v q a),
        FN.toMarkedClass U.marked = FN.toMarkedClass V.marked → value w p = value v q) :
    ∃ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f ∧
      (∀ z, f (markedToReferenceOrderedCutCover S b z) = cp z) ∧
      ∀ {w : ℝ} (p : Actual[D,β,w]) (U : OriginalMarkedWindowTransport A hc W₀ hg β D w p a),
        f (markedToReferenceOrderedCutCover S b (FN.toMarkedClass U.marked)) = value w p := by
  have hEq {w : ℝ} (p : Actual[D,β,w]) (U : OriginalMarkedWindowTransport A hc W₀ hg β D w p a)
      (z : MarkedClass P) (hz : FN.toMarkedClass U.marked = z) : cp z = value w p := by
    obtain ⟨_,q,V,he,_,hq⟩ := hU z
    rw [hq]
    exact hInv q p V U (he.trans hz.symm)
  have hStab (j : J) (z : MarkedClass P) : cp (j.val • z) = cp z := by
    obtain ⟨_,p,U,hz,hp,hq⟩ := hU z
    have hX : (S).moduli (FN.toUnmarkedClass U.marked) = p.1 :=
      (congrArg (S).q hz).trans hp.symm
    obtain ⟨V,hV⟩ := original_tuple_remark A hc W₀ hg a ha β D _ p U hX j
    rw [hz] at hV
    exact (hEq p V _ hV).trans hq.symm
  refine ⟨referenceOrderedCutLift S b cp hStab,
    measurable_referenceOrderedCutLift S b cp hStab hM,fun _ => rfl,?_⟩
  intro w p U
  exact hEq p U _ rfl

end WP.V5.GenuineChildCut
