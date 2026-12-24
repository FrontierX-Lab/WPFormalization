import Papers.WP.Proof.Local.ActualAnnularSimpleMean.ActualExceptionalWaist
import Papers.WP.Proof.Local.PositiveTupleExpansion.OriginalW3

/-! The exact ordered-tuple decomposition and unoriented waist expectation
with the same original WP law in every stable signature. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.RandomGeometry WP.Critical
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.AnnularBound
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierIntegrability WP.V5.Local.CarrierPartition
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.SupportConjugation
open WP.V5.Local.SupportEquivalence
open WP.V5.Local.SupportEvent WP.V5.Local.ClusterBoundaries WP.V5.Stage1.FinitePrimitive
open WP.V5.Local.FilledComponent WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.CyclicUnfold
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof WP.V5.Local.AnnularBorel
open WP.V5.RawFibre WP.V5.RootFunctional WP.V5.NativeRootBudget
open WP.V5.AnnularMean WP.V5.OuterSigned

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "hc₀" => actual_wp_ambient_complete_of_cohomological_comparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "MI₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

set_option maxHeartbeats 4000000 in
-- Both sides are evaluated on the same canonical marked surface and full cut volumes.
/-- W.8 on the actual WP probability law, including both exceptional ambient types. -/
theorem actual_unoriented_waist_expectation {g n : ℕ} (hs : Stable g n)
    (R : ℝ) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    let q := annularWeight R j f.val
    let waist (X : (G₀).Moduli g n (fun _ => 0)) :=
      ∑' γ : WP.V5.Stage1.PositiveTupleSplit.SimpleCurve ((A₀).model g n X),
        hyperbolicSignedFibre (((A₀).model g n X).curves.length γ.val)
          (((A₀).model g n X).curves.representative γ.val).period_pos R j (extendWindowTest f.val)
    Integrable waist (wpProbability G₀ g n) ∧
      (∫ X, waist X ∂wpProbability G₀ g n) =
        ∑ o : (T₀).Orbit g n 1, (((T₀).cut o).orientationStabilizerIndex : ℝ)⁻¹ *
          ∫ L in Icc 0 R, q L * L *
            (((T₀).cut o).volumeProduct G₀ (fun _ => L) / cuspVolume G₀ g n) :=
  actual_waist_wp_mean_w8_all_signatures A₀ T₀ MI₀ AC₀
    actual_exceptional_waist_continuous_input hs R j hj f

set_option maxHeartbeats 6500000 in
-- The support, physical fibres and expectation use the same dependent moduli models.
/-- W.3 with the same physical supporting pieces for each tuple and its WP expectation. -/
theorem actual_exact_ordered_tuple_expansion :
    ∃ (support : ∀ (g n : ℕ) (X : (G₀).Moduli g n (fun _ => 0)),
        SupportingPieceClassics ((A₀).model g n X) (hc₀ g n X)) (F : FibreFamily G₀),
      (∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation ((W₀).typeData a b st).referencePeripheral L),
        F a b st L hL R hR j hj f (((J₀).typeSource a b st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup
              ((W₀).typeData a b st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
        (f : BorelWindowTest R j),
      (∀ X : (G₀).Moduli g n (fun _ => 0),
        (∫ fr : FrameBundle ((B₀).group g n hs X),
          ∑ t : OrderedTuple (frameConfiguration ((B₀).group g n hs X) R fr).atoms j,
            f.val (orderedTupleInWindow ((B₀).group g n hs X) R fr j t)
          ∂frameMeasure ((B₀).group g n hs X)) =
          (n : ℝ) * WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val +
          originalWaistWindowSum A₀ g n R j f X +
          nonannularCarrierWindowSumOnSupport A₀ hc₀ B₀ g n hs R j f X (support g n X)) ∧
      (rootCap R j + 2 < g →
        (∫ X, nonannularCarrierWindowSumOnSupport A₀ hc₀ B₀ g n hs R j f X (support g n X)
            ∂wpProbability G₀ g n) =
          literalFullFormula F g n R hR j hj f) ∧
      Integrable (originalWaistWindowSum A₀ g n R j f) (wpProbability G₀ g n) ∧
      (∫ X, originalWaistWindowSum A₀ g n R j f X ∂wpProbability G₀ g n) =
        ∑ o : (T₀).Orbit g n 1, (((T₀).cut o).orientationStabilizerIndex : ℝ)⁻¹ *
          ∫ L in Icc 0 R, annularWeight R j f.val L * L *
            (((T₀).cut o).volumeProduct G₀ (fun _ => L) / cuspVolume G₀ g n) :=
  actual_ordered_tuple_expansion_w3_with_support A₀ hc₀ B₀ W₀ J₀ T₀ MI₀ AC₀
    actual_exceptional_waist_continuous_input

end WP.V5.GenuineChildCut
