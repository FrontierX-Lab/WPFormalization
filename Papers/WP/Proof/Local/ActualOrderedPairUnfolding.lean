import Papers.WP.Proof.Local.TwoRootKernelFold.OrderedCoefficientIntegral
import Papers.WP.Proof.Local.TwoCarrierTypedOuter.AllTypes
import Papers.WP.Proof.Local.TwoCarrierTypedOuter.DenseLimit
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! The ordered two-carrier expansion on the common WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Stage1.PairTypedOuter

open Set Filter MeasureTheory
open scoped ENNReal BigOperators _root_.Topology
open WP.V5.Stage1.PairTypedEdges
open WP.V5.Stage1.PairHistogram
open WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.FullPairSource
open WP.External
open WP.Critical
open WP.V5.Local
open WP.V5.Local.TupleIntegral
open WP.V5.RawFibre
open WP.External.HyperbolicPacking
open WP.V5.Local.Joint
open WP.V5.Local.Representation
open WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.PairTypedSigned
open WP.V5.Stage1.PairSigned
open WP.V5.Stage1.PairSignedKernel
open WP.V5.Stage1.RootedGenus
open WP.V5.Spectral
open WP.V5.ActualSignedFibre
open WP.V5.ActualCutFibres
open WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.SkeletonSeries
open WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PairTypedWP
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes
open WP.V5.SourceUnbox
open WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.PairTypeEvent
open WP.V5.Stage1.GlobalPairWP
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.DisjointSourceWindow

set_option maxHeartbeats 3800000 in
-- Both represented signed tests and their dependent supporting pieces are specialized.
/-- The ordered exterior integral with both signed tests on the canonical WP source. -/
theorem joint_ordered_signed_coefficient :
    ∃ (support : ∀ (g n : ℕ) (X : (G₀).Moduli g n (fun _ => 0)),
        ShortSupportingPieceGeometry.SupportingPieceClassics ((A₀).model g n X)
          ((AC₀).complete_domain g n X))
      (F : FibreFamily (G₀)),
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation ((W₀).typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f (((markedBoundarySource J₀).slices.typeSource g n
          st).toOriginal L hL (toModuli rho)) =
          signedFibre (representedCoreGroup ((W₀).typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (g n : ℕ) (_hn : 1 ≤ n)
        (hs : WP.Stable g n) (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0))
        (k1 k2 : ℕ) (tg ta : Fin 2 → ℕ)
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k),
      let K := fun X => physicalTypedSignedPairSum ((A₀).model g n X) ((AC₀).complete_domain g n
        X)
        ((B₀).regularity g n hs X) (WP.V5.Stage1.CoherentLift.chosenWPLift (W₀) g n hs X)
        (sourceCuspEquivAtWPLift (W₀) g n hs X) (support g n X) k1 k2 tg ta R S j k
        (extendWindowTest f.val) (extendWindowTest q.val)
      Integrable K (wpProbability (G₀) g n) ∧
      (∀ p : SlotPattern (k1+k2), Integrable (fun x : PositiveLengths (Fintype.card p.Edge) =>
        orderedExteriorCoefficient F p g n tg ta x R S hR hS j k hj hk f q)
          positiveLengthMeasure) ∧
      (∀ p : EmptyPatternIndex (k1+k2),
        Integrable (fun x : PositiveLengths (Fintype.card (EmptyPair p.val)) =>
          orderedEmptyCoefficient F p g n tg ta x R S hR hS j k hj hk f q)
            positiveLengthMeasure) ∧
      (∫ X, K X ∂wpProbability (G₀) g n) =
        originalOrderedCoefficientIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q := by
  obtain ⟨support, F, hF, h⟩ :=
    actual_ordered_signed_pair_expectation_coefficient W₀ (markedBoundarySource J₀).slices
  exact ⟨support, F, hF, h T₀⟩

set_option maxHeartbeats 3800000 in
-- Both represented signed tests and their dependent supporting pieces are specialized.
/-- Two ordered carriers with the original disjointness and summable unfolded terms. -/
theorem joint_nested_pair_unfolding :
    ∃ (support : ∀ (g n : ℕ) (X : (G₀).Moduli g n (fun _ => 0)),
        SupportingPieceClassics ((A₀).model g n X) ((AC₀).complete_domain g n X)) (F :
          FibreFamily (G₀)),
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation ((W₀).typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f (((markedBoundarySource J₀).slices.typeSource g n
          st).toOriginal L hL (toModuli rho)) =
          signedFibre (representedCoreGroup ((W₀).typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (g n : ℕ) (hs : WP.Stable g n)
        (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0))
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k),
        let I := fun X => physicalSignedPairSum ((A₀).model g n X) ((AC₀).complete_domain g n X)
          ((B₀).regularity g n hs X) (support g n X) R S j k
          (extendWindowTest f.val) (extendWindowTest q.val)
        let term (t : OrderedPairType) := nestedPrintedIntegral F g n t.1 t.2.1 t.2.2.1 t.2.2.2
          R S hR hS j k hj hk f q
        Integrable I (wpProbability (G₀) g n) ∧ Summable term ∧
          (∫ X,I X ∂wpProbability (G₀) g n) = ∑'t,term t := by
  obtain ⟨support, F, hF, h⟩ :=
    exists_actual_global_nested_signed_pair_unfolding_with_support W₀ (markedBoundarySource
      J₀).slices
  exact ⟨support, F, hF, h T₀⟩

set_option maxHeartbeats 3800000 in
-- Both represented signed tests and their dependent supporting pieces are specialized.
/-- One supporting family works throughout the dense limit. -/
theorem joint_all_types_dense_limit :
    ∃ (support : ∀ (g n : ℕ) (X : (G₀).Moduli g n (fun _ => 0)),
        WP.External.ShortSupportingPieceGeometry.SupportingPieceClassics ((A₀).model g n X)
          ((AC₀).complete_domain g n X))
      (F : FibreFamily (G₀)),
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation ((W₀).typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f (((markedBoundarySource J₀).slices.typeSource g n
          st).toOriginal L hL (toModuli rho)) =
          signedFibre (representedCoreGroup ((W₀).typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (gs ns : ℕ → ℕ)
        (hs : ∀ i, WP.Stable (gs i) (ns i))
        (_hg : Tendsto gs atTop atTop)
        (_hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
        (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
        (f : BorelWindowTest R j) (q : BorelWindowTest S k),
        let B := orderedPhysicalTypeBox (pairRootCap R S j k)
        let L := ∑ t ∈ B, ∑ p : SlotPattern (t.1+t.2.1),
          criticalSignedOrderedPattern F p t.2.2.1 t.2.2.2 R S hR hS j k hj hk f q
        Tendsto (fun i =>
          (∫ X, physicalSignedPairSum ((A₀).model (gs i) (ns i) X) ((AC₀).complete_domain (gs i)
            (ns i) X)
            ((B₀).regularity (gs i) (ns i) (hs i) X) (support (gs i) (ns i) X)
            R S j k (extendWindowTest f.val) (extendWindowTest q.val)
            ∂wpProbability (G₀) (gs i) (ns i)) / (ns i : ℝ)^2) atTop (𝓝 L) ∧
        Tendsto (fun i =>
          (∑ t ∈ B, ∑ p : SlotPattern (t.1+t.2.1),
            signedOrderedPatternIntegral F true p (gs i) (ns i) t.2.2.1 t.2.2.2
              R S hR hS j k hj hk f q) / (ns i : ℝ)^2) atTop (𝓝 L) := by
  obtain ⟨support, F, hF, h⟩ :=
    exists_original_signed_disjoint_all_types_dense_limit_with_support W₀ (markedBoundarySource
      J₀).slices
  exact ⟨support, F, hF, h T₀⟩

end WP.V5.Stage1.PairTypedOuter
