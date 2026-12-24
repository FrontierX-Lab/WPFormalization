import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRecognition
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceOrientedCosetIndex
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! The actual reference WP unfolding carries the exact original target
orientation factor after the real marked cut descriptor is identified. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 690000

open Set Function MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Stage1.DisjointCarriers WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n r : ℕ} {hg : WP.Stable g n}
  (W₀ : ClassicalWPSource B) (S : ClassicalWPTypeSource B g n hg)
  (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (b : Fin r → PSLAxis S.reference.val) (hs : IsSimpleCut S.reference.val b)
local notation "M" => MarkedClass S.referencePeripheral
local notation "K" => MappingClass S.referencePeripheral S.markingGroup
local notation "κ" => prescribedNativeTuple S.reference.val l b
local notation "hTuple" => prescribedNativeTuple_simple_disjoint S.reference.val l b hs
local notation "β" => peripheralCuspClassEquiv S.reference.val l S.referencePeripheral
local notation "T" => cutData l.group κ (hTuple).1 (hTuple).2.1 (hTuple).2.2
  (actual_reference_native_finite_area S.reference l) β
local notation "ρ" => markedToReferenceOrderedCutCover S (fun i => (b i).deck)

local instance sourceOrientationFactorAction : MulAction K M := S.markingAction.action

include W₀ in
/-- Full unnormalised WP integration on the actual ordered cut cover is
one copy of the oriented sum divided by the physical target descriptor's
literal orientation-stabilizer index. -/
theorem original_target_orientation_factor_measured
    (D : MulticurveCutData n r) (hD : (T).Isomorphism D) :
    ∃ τ : G.Moduli g n (fun _ => 0) → M, Measurable τ ∧ Function.RightInverse τ S.q ∧
      ∀ F : ReferenceOrderedCutCover S (fun i => (b i).deck) → ℝ≥0∞, Measurable F →
        Measurable (fun q => ∑' c : K ⧸ referenceOrientedAmbientStabilizer S b,
          F ((ρ) (c.out⁻¹ • τ q))) ∧
        (∫⁻ z, F z ∂referenceOrderedCutWP S (fun i => (b i).deck)) =
          (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
            (∫⁻ q, ∑' c : K ⧸ referenceOrientedAmbientStabilizer S b,
              F ((ρ) (c.out⁻¹ • τ q)) ∂G.wpMeasure g n (fun _ => 0)) := by
  have hIndex := (original_reference_cut_orientation_index W₀ S l b hs).trans hD.orientationStabilizerIndex_eq
  rw [← hIndex]
  exact reference_ordered_cut_wp_eq_oriented_coset_lintegral S b l

end WP.V5.GenuineChildCut
