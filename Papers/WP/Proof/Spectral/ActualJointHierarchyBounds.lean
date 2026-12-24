import Papers.WP.Proof.Statements.RecursiveExpansions
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyBorel
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyProbability
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.OrderedWindowComparison
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ActualWindowComparison
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.OriginalLeafTrials
import Papers.WP.Proof.Spectral.FixedEnergy.UniformIsolatedPants
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional
import Papers.WP.Proof.Geometry.ActualFullCollarOnWP
import Papers.WP.Proof.External.Classical.ActualCuspCoreDirichletCheeger
import Papers.WP.Proof.Spectral.Funnel.LongWaist

/-! All-order hierarchy, supercritical comparison, cusp-zero tail and compact trials. -/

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

open WP.V5.Spectral WP.V5.Task2.CriticalMoving.Wrappers
local notation "U₀" => markedBoundaryCarrier AC₀ J₀ μ₀
local notation "Y₀" => actual_joint_spectral_regularity
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "X₀" => actualJointSpectralGeometry
local notation "Λ₀" =>
  WP.V5.AmbientSpectral.AmbientSpectralRealization.toLegacy (A := U₀)
    actualJointSpectralRealization

namespace WP



theorem joint_uniform_recursive_expansions :
    HigherOrder.UniformRecursiveExpansionsTarget jointTheory :=
  uniform_recursive_expansions jointTheory

end WP

namespace WP.V5.Stage1.DenseCuspZero

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP WP.External WP.External.HyperbolicPacking WP.Critical
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.DenseGeometry

theorem joint_measurable_sourceNativeGeodesicPenalty :
    ∀ {g n : ℕ} (_hs : Stable g n)
    (_h11 : (g,n) ≠ (1,1)) (_h20 : (g,n) ≠ (2,0)) (β : ℝ) (_hβ : 0 ≤ β),
    Measurable (sourceNativeGeodesicPenalty (W₀) β g n) :=
  measurable_sourceNativeGeodesicPenalty W₀ T₀ J₀

end WP.V5.Stage1.DenseCuspZero

namespace WP.V5.Stage1.DenseCuspZero

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP WP.External WP.External.HyperbolicPacking WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.DenseGeometry WP.V5.DenseScales WP.V5.DenseShifts

theorem joint_source_native_cusp_zero_proposition_r1 :
    ∀ {b : ℝ} (_hb : 0 < b) (_hSmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4)),
    (∃ C t₀ K : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < K ∧
      ∀ g n : ℕ, K ≤ (g:ℝ) → K*(g:ℝ) ≤ n → ∀ t : ℝ, 0 < t → t < t₀ →
        wpProbability (G₀) g n {X | sourceCuspZeroEta (W₀) b g n X ≤ ENNReal.ofReal t} ≤
          ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*t^3+t/Real.sqrt (n:ℝ)))) ∧
    (∀ (n : ℕ → ℕ), DenseGrowth n → ∀ L : ℝ,
      Tendsto (fun g => wpProbability (G₀) g (n g)
        {X | ENNReal.ofReal (denseS jointTheory g (n g)) * sourceCuspZeroEta (W₀) b g (n g) X ≤
          ENNReal.ofReal L})
        atTop (𝓝 0)) :=
  source_native_cusp_zero_proposition_r1 W₀ T₀ R₀ μ₀ J₀ compactCoreDirichletCheeger_actual

end WP.V5.Stage1.DenseCuspZero

namespace WP.V5.Stage1.SupercriticalActualRates

open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.ActualLowSpaceJ
open WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.SupercriticalStar WP.V5.DenseShifts
open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

theorem joint_original_supercritical_ordered_window_comparison :
    ∀ (n : ℕ → ℕ)
    (_hn : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop)
    (a C_M t : ℝ) (_ha : 0 < a) (_hC : 0 < C_M) (_ht : 0 ≤ t),
    let q (g : ℕ) := primitivePlanarEffectiveScale g (n g)
    let dist (g : ℕ) := supercriticalWindowDistortion (q g) a C_M t
    Tendsto dist atTop (𝓝 1) ∧
      ∀ᶠ g in atTop, ∀ {r : ℕ} (hs : Stable g (n g)) (X : (G₀).Moduli g (n g) (fun _ => 0))
        (o : (T₀).Orbit g (n g) r) (f : Fin r → (H₀).Primitive g (n g) X) (hf : (T₀).orbitMem o
          X f),
        let B := (A₀).model g (n g) X
        let hc := (AC₀).complete_domain g (n g) X
        let l := sourceLift (W₀) g (n g) hs X
        letI : DiscreteTopology l.group := source_lift_discrete B.surface l
        letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
        let F := cutClasses B.surface hc B.curves l (physicalCut (A₀) X f)
        let pieces := ((K₀).cut o X f hf).piece
        let (δ,b,K,R,τ) := supercriticalCutoffs (q g) C_M
        ∀ (p : Fin ((T₀).cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F),
          (∀ i, sourceImage B hc l F (p i) = (pieces i).point '' intrinsicInterior (pieces
            i).model) →
          ∀ (side : Fin r → Finset (Fin ((T₀).cut o).components)) (root : Fin ((T₀).cut
            o).components),
          0 < ((T₀).cut o).genus root →
          (∀ i, ((T₀).cut o).IsSide i (side i)) → (∀ i, ((T₀).cut o).SideGenus (side i) 0) →
          (∀ i, ((((T₀).cut o).cuspSet (side i)).card : ℝ) ≤ K) →
          (∀ i, (H₀).length (f i) ≤ δ) → X ∉ nestedPathEvent (T₀) (physicalP*R) δ →
          (∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
            (pieceDomain l.group F (p i))
            (pieceDomain_interior_nonempty l.group F (p i) (hp i)) (supercriticalPieceGap (q g)
              a)) →
          let E := retainedSourceEdges (A₀) (T₀) (AC₀) o X f l p side (actualTrimmedAmbient
            l.group F b) b τ
          let m₀ := nativeRetainedRootMass (A₀) (T₀) (AC₀) o X f l p side b τ
          let m := nativeRetainedLeafMass (A₀) (T₀) (AC₀) o X f l p side b τ
          let κ := nativeRetainedConductance (A₀) (T₀) (AC₀) o X f l p side b τ
          ∀ j : Fin (Fintype.card (Fin E.card)),
          let μ := (starMatrix_hermitian m₀ m κ).eigenvalues₀ j.rev
          let rank := sourceDensePositiveQuarterRank (W₀) (closed_source_graph_certificates W₀)
            (Y₀) g (n g) j.val X
          μ ≤ t / Real.sqrt (q g) →
            0 < rank ∧ rank < 1/4 ∧ μ / dist g ≤ rank ∧ rank ≤ μ ∧
            supercriticalScale jointTheory g (n g) * rank =
              (orderedPoint (sourceDenseSpectrumPointAg (W₀) (closed_source_graph_certificates
                W₀) (Y₀) g (n g) X) j.val).toReal :=
  original_supercritical_ordered_window_comparison A₀ T₀ AC₀ K₀ W₀
    (closed_source_graph_certificates W₀) Y₀ (WP.V5.Stage1.CollarLifted.actual_collar_geometry
      A₀ T₀ AC₀)

end WP.V5.Stage1.SupercriticalActualRates

namespace WP.V5.Stage1.SupercriticalActualRates

open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualLowSpaceJ WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Spectral.SupercriticalStar
open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

theorem joint_actual_supercritical_window_count_sandwich :
    ∀ (n : ℕ → ℕ)
    (_hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (a C_M t : ℝ) (_ha : 0 < a) (_hC : 0 < C_M) (_ht : 0 ≤ t),
    let q (g : ℕ) := primitivePlanarEffectiveScale g (n g)
    let distortion g := supercriticalWindowDistortion (q g) a C_M t
    Tendsto distortion atTop (𝓝 1) ∧
      ∀ᶠ g in atTop, ∀ {k : ℕ} (X : (G₀).Moduli g (n g) (fun _ => 0))
        (o : (T₀).Orbit g (n g) k) (f : Fin k → (H₀).Primitive g (n g) X)
        (hf : (T₀).orbitMem o X f) (l : SL2Lift (sourceDeck ((A₀).model g (n g) X).surface)),
        let B := (A₀).model g (n g) X
        let hc := (AC₀).complete_domain g (n g) X
        letI : DiscreteTopology l.group := source_lift_discrete B.surface l
        letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
        let F := cutClasses B.surface hc B.curves l (physicalCut (A₀) X f)
        let pieces := ((K₀).cut o X f hf).piece
        let (δ,b,K,R,τ) := supercriticalCutoffs (q g) C_M
        let γ := supercriticalPieceGap (q g) a
        ∀ (p : Fin ((T₀).cut o).components → ℍ) (hp : ∀ j, p j ∈ cutOpen l.group F),
          (∀ j, sourceImage B hc l F (p j) = (pieces j).point '' intrinsicInterior (pieces
            j).model) →
          ∀ (side : Fin k → Finset (Fin ((T₀).cut o).components))
            (root : Fin ((T₀).cut o).components),
          (0 < ((T₀).cut o).genus root) →
          (∀ j, ((T₀).cut o).IsSide j (side j)) →
          (∀ j, ((T₀).cut o).SideGenus (side j) 0) →
          (∀ j, ((((T₀).cut o).cuspSet (side j)).card:ℝ) ≤ K) →
          (∀ j, (H₀).length (f j) ≤ δ) →
          X ∉ nestedPathEvent (T₀) (physicalP*R) δ →
          (∀ j, originalNeumannVarianceGap (pieceGroup l.group F (p j))
            (pieceDomain l.group F (p j))
            (pieceDomain_interior_nonempty l.group F (p j) (hp j)) γ) →
          ∀ (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph
            l.group)),
            ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)) →
            ∀ Λ ∈ Icc 0 (t/Real.sqrt (q g)),
              let m₀ := nativeRetainedRootMass (A₀) (T₀) (AC₀) o X f l p side b τ
              let m := nativeRetainedLeafMass (A₀) (T₀) (AC₀) o X f l p side b τ
              let κ := nativeRetainedConductance (A₀) (T₀) (AC₀) o X f l p side b τ
              (starPositiveCount m₀ m κ Λ : ℝ≥0∞) ≤
                ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ∧
              ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} ≤
                (starPositiveCount m₀ m κ (distortion g * Λ) : ℝ≥0∞) :=
  actual_supercritical_window_count_sandwich A₀ T₀ AC₀ K₀
    (WP.V5.Stage1.CollarLifted.actual_collar_geometry A₀ T₀ AC₀)

end WP.V5.Stage1.SupercriticalActualRates

namespace WP.V5.Stage1.NativePantsBoundaryPeriod

open Set MeasureTheory WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Stage1.PrimitiveTransport
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.IntrinsicBoundary
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.ModelCoreBudget
open scoped UpperHalfPlane MatrixGroups ENNReal

theorem joint_source_uniform_original_pants_leaf_trials :
    ∀ (d S : ℝ) (_hd₀ : 0<d) (ζ : ℝ) (_hζ : 0<ζ),
    ∃ T : ℝ,0<T ∧ ∀ (g n k : ℕ) (o : (T₀).Orbit g n k)
      (X : (G₀).Moduli g n (fun _=>0)) (κ : Fin k→(H₀).Primitive g n X) (hκ : (T₀).orbitMem o X κ)
      (_hB : DeckRegularity ((A₀).model g n X).surface)
      (l : SL2Lift (sourceDeck ((A₀).model g n X).surface)),
    let B := (A₀).model g n X
    let hc := (AC₀).complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let FB := physicalCut (A₀) X κ
    let F := cutClasses B.surface hc B.curves l FB
    let Q := sourceFiniteCutPiece B hc l FB (physicalCut_simple (A₀) (T₀) (AC₀) o X κ hκ)
      (physicalCut_disjoint (A₀) (T₀) (AC₀) o X κ hκ)
    ∀ (leaf : Fin k→Fin ((T₀).cut o).components)
      (_hleaf : ∀ i,PantsLeafData ((T₀).cut o) i (leaf i))
      (i : Fin k) (_hWaist : (H₀).length (κ i)∈Icc d S),
      ∃ (z : ℍ) (hz : z∈cutOpen l.group F),
        sourceImage B hc l F z=
          (CutComponentRealization.piece ((K₀).cut o X κ hκ) (leaf i)).point ''
            intrinsicInterior (CutComponentRealization.piece ((K₀).cut o X κ hκ) (leaf i)).model ∧
        Nonempty (SameImageCompletionData (Q z hz)
          (CutComponentRealization.piece ((K₀).cut o X κ hκ) (leaf i))) ∧
        ActualBudgetedCutTrial l.group F z (modelEnergy ((H₀).length (κ i))) ζ T :=
  source_uniform_original_pants_leaf_trials J₀ FunnelLongWaist.literalFunnelFamily
    (by unfold WP.Stable; omega) T₀ AC₀ K₀

end WP.V5.Stage1.NativePantsBoundaryPeriod

namespace WP.V5.Stage1.FixedEnergy

open Set MeasureTheory WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.PreassignedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Stage1.CriticalMatching
open WP.V5.Stage1.ModelCoreBudget WP.V5.Stage1.CutNeighborhood
open WP.V5.Stage1.NativePantsBoundaryPeriod
open scoped UpperHalfPlane MatrixGroups ENNReal

theorem joint_source_uniform_isolated_pants_lower_count :
    ∀ (d S : ℝ) (_hd₀ : 0 < d) (t η : ℝ) (_ht : 0 < t) (_ht4 : t < 1 / 4) (_hη : 0 < η),
    ∃ radius : ℝ, 0 < radius ∧ ∀ (g n k : ℕ) (o : (T₀).Orbit g n k)
      (X : (G₀).Moduli g n (fun _ => 0)) (κ : Fin k → (H₀).Primitive g n X) (hκ : (T₀).orbitMem
        o X κ)
      (_hB : DeckRegularity ((A₀).model g n X).surface)
      (l : SL2Lift (sourceDeck ((A₀).model g n X).surface)),
    let B := (A₀).model g n X
    let hc := (AC₀).complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut (A₀) X κ)
    ∀ (leaf : Fin k → Fin ((T₀).cut o).components) (_hleaf : ∀ i, PantsLeafData ((T₀).cut o) i
      (leaf i))
      (_hWaists : ∀ i, (H₀).length (κ i) ∈ Icc d S)
      (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
      (_hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))
      (_hβ : ∀ i, modelEnergy ((H₀).length (κ i)) ≤ t - η),
    ∃ (z : Fin k → ℍ), (∀ i, z i ∈ cutOpen l.group F) ∧
      (∀ i, sourceImage B hc l F (z i) =
        (CutComponentRealization.piece ((K₀).cut o X κ hκ) (leaf i)).point ''
          intrinsicInterior (CutComponentRealization.piece ((K₀).cut o X κ hκ) (leaf i)).model) ∧
      ((∀ i, InjOn (ambientMap l.group F (z i)) (coreNeighborhood l.group F (z i) radius)) →
        Pairwise (fun i j => Disjoint
          (ambientMap l.group F (z i) '' coreNeighborhood l.group F (z i) radius)
          (ambientMap l.group F (z j) '' coreNeighborhood l.group F (z j) radius)) →
        ((k - 1 : ℕ) : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ t}) :=
  source_uniform_isolated_pants_lower_count J₀ FunnelLongWaist.literalFunnelFamily
    (by unfold WP.Stable; omega) T₀ AC₀ K₀

end WP.V5.Stage1.FixedEnergy
