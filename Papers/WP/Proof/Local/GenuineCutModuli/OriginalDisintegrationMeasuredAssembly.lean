import Papers.WP.Proof.Local.GenuineCutModuli.OriginalWeightedPhysicalCutUnfolding
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredCutOuterIntegral

/-! The outer original cut-cover identity and the actual fixed-length
fibre law assemble the exact invariant observable conclusion. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (hg : Stable g n) (D : MulticurveCutData n r)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => MarkedClass P
local notation "μ" => markedFNMeasure (S).fn
local notation "X" => PositiveLengths r
local notation "Y" => (Fin r → ℝ) × CutFNPositiveChildren D
local notation "ν" => Measure.pi (fun c : Fin D.components => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
local notation "υ" => (volume : Measure (Fin r → ℝ)).prod ν
local notation "Q" => CutModuli (W0 := W₀) (D := D) J st
local notation "read" U:max => markedParametersToCutModuli W₀ J D st U
local notation "chartPoint" x:max z:max => markedCutOfJointCoordinates W₀ J D st x z
local notation "L" parent:max => chosenSourceLift (A.model g n parent).surface

local instance originalDisintegrationMarkingAction : MulAction (MappingClass P (S).markingGroup) M :=
  (S).markingAction.action

variable (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (a : Fin r → PSLAxis (W₀.typeData g n hg).reference.val)
  (ha : IsSimpleCut (W₀.typeData g n hg).reference.val a)

local notation "D₀" => cutData l.group (prescribedNativeTuple R l a)
  (prescribedNativeTuple_simple_disjoint R l a ha).1
  (prescribedNativeTuple_simple_disjoint R l a ha).2.1
  (prescribedNativeTuple_simple_disjoint R l a ha).2.2
  (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)
local notation "T" => referenceOrderedOrientedStabilizer (S).markingGroup a
local notation "δ" => fun p : M => fun i : Fin r => originalCompleteMarkedLength (a i).deck p

/-- The marked chart and its genuine fixed-length action give the exact
unfolded formula, with no change to the prescribed pointwise family. -/
theorem original_disintegration_conclusions_of_actual_measured_chart
    (changeShape : (D₀).Isomorphism D)
    (β : ∀ parent : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass (L parent).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) (fun parent => β parent) W₀ hg)
    (W : ℝ) (F : ∀ p : ActualPoint A hc β D W,
      PieceTuple (G := G) D (actualLengths A hc β D W p).val)
    (hF : PointwiseReindexedFamily A hc β D W W₀ J st F)
    (U : M → MarkedParameters W₀ D st) (hU : Measurable U)
    (hWindow : OriginalMarkedWindowChildMap A hc W₀ J hg β D st a U)
    (C : M ≃ᵐ X × Y) (hC : MeasurePreserving C μ (positiveLengthMeasure.prod υ))
    (hRead : ∀ p : M, U p = chartPoint (C p).1 (C p).2.2)
    (hLength : ∀ p : M, δ p = (C p).1.val)
    (hFibre : ∀ (ψ : Q → ℝ≥0∞), Measurable ψ →
      ∀ (w : M → ℝ≥0∞), Measurable w → (∀ p, (∑' k : T, w (k • p)) = 1) →
      ∀ x : X, (∫⁻ z : Y, ψ (read (chartPoint x z.2)) * w (C.symm (x,z)) ∂υ) =
        (∫⁻ y : PieceTuple (G := G) D x.val, ψ ⟨x,y⟩ ∂pieceWP (G := G) D x.val) *
          ∏ i, ENNReal.ofReal (x.val i)) :
    DisintegrationConclusions A hc β D W W₀ J st F := by
  intro ψ hψ hInvariant
  obtain ⟨w,hw,hWeight,hMeas,hInt⟩ := original_weighted_physical_cut_unfolding_of_child_map A hc W₀ J hg
    l a ha β D changeShape st hLabels W F hF ψ hψ hInvariant U hU hWindow
  refine ⟨hMeas,measurable_pieceWP_lintegral W₀ J D st ψ hψ,?_⟩
  rw [hInt,lintegral_original_weighted_cut_from_physical_fibres W₀ J hg D st
    C hC U δ hRead hLength w hw W ψ hψ (hFibre ψ hψ w hw hWeight)]

end WP.V5.GenuineChildCut
