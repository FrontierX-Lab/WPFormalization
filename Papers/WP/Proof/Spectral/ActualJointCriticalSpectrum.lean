import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalOrthogonal
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalOrdered
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.PhysicalCutoffMean
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.LiteralProbability
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Original critical count, ordered spectrum and moving tail on one actual WP family. -/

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

open WP.V5.Spectral
local notation "U₀" => markedBoundaryCarrier AC₀ J₀ μ₀
local notation "Y₀" => actual_joint_spectral_regularity
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "X₀" => actualJointSpectralGeometry
local notation "Λ₀" =>
  WP.V5.AmbientSpectral.AmbientSpectralRealization.toLegacy (A := U₀)
    actualJointSpectralRealization

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral CriticalMeanProof CriticalCountProof
open FunnelLongWaist FunnelEnergyProof NativeFullAssembly
open WP.V5.Stage1.CriticalExceptionalActual WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.CriticalSplit
open scoped _root_.Topology

theorem joint_literal_critical_orthogonal_spectrum :
    let hGraph := closed_source_graph_certificates (W₀)
    ∃ hE : ModelEnergyRange,
      Measurable (waistToEnergy hE) ∧
      (∀ s : Waist, (waistToEnergy hE s).val = actualFunnelEnergy literalFunnelFamily s) ∧
      (∀ c : ℝ, 0 < c → ∃ hnu : IsFiniteMeasureOnCompacts (energyIntensity c hE),
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i)),
          CriticalRegime gs ns c →
            JoinedCriticalConclusion (literalSequence (W₀) hGraph gs ns hs)
              (sequenceTotalCertificates (W₀) hGraph (Y₀) gs ns hs) (sequenceCuspData (W₀)
                hGraph gs ns hs)
              (sequenceSplitCertificates (W₀) hGraph (Y₀) gs ns hs) c hE hnu) ∧
      UniformCuspidalExclusionTarget (B₀) (literalFamily (W₀) hGraph) (literalCuspData (W₀)
        hGraph)
        (Y₀).uniformRegularity ∧
      ∀ (E : SourceEisensteinFamily (W₀) hGraph), SourceEisensteinIdentification (W₀) hGraph E →
        ∀ g n (X : (G₀).Moduli g n (fun _ => 0)),
          (actualResidualPoint (W₀) hGraph (Y₀) g n X).toMeasure =
            sourceEisensteinResidueMeasure (W₀) hGraph E g n X :=
  literal_critical_orthogonal_spectrum G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) Y₀ X₀ Λ₀
    normalizedHuangBump T₀ AC₀ K₀ μ₀ R₀

end WP.V5.Task2.CriticalMoving.Wrappers

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory ProbabilityTheory WP.Probability
open WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.AmbientSpectral
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ModelGap
open WP.V5.Stage1.PantsUI WP.V5.Stage1.PantsTrimming
open WP.RandomGeometry
open scoped ENNReal NNReal _root_.Topology CompactlySupported

theorem joint_original_critical_ordered_spectrum :
    ∀ (gs ns : ℕ → ℕ)
    (c : ℝ) (_hc : 0 < c) (_hgs : Tendsto gs atTop atTop)
    (_hn : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c)),
    let μ (i : ℕ) := wpProbability (G₀) (gs i) (ns i)
    ∃ (hE : ModelEnergyRange) (hν : IsFiniteMeasureOnCompacts (energyIntensity c hE)),
      ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _ := hν; IsPoissonPointProcessLaw ActualOperator.LowEnergy
          (energyIntensity c hE) Q) ∧
        (∀ k : ℕ, LawConverges μ (fun _ X (j : Fin k) => originalCriticalEnergy (X₀) X j.val)
          Q (fun ξ (j : Fin k) => orderedCriticalEnergy ξ j.val)) ∧
        ∀ j : ℕ, Tendsto (fun i => μ i {X |
          ∃ ell, (X₀).positiveEigenvalue X (j+1) = some ell ∧ ell < 1/4}) atTop (𝓝 1) :=
  original_critical_ordered_spectrum G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) Y₀ X₀ Λ₀
    normalizedHuangBump T₀ AC₀ K₀ μ₀ R₀

end WP.V5.Task2.CriticalMoving.Wrappers

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral CriticalMeanProof CriticalCountProof
open FunnelLongWaist FunnelEnergyProof NativeFullAssembly
open WP.V5.Stage1.CriticalExceptionalActual WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Stage1.ActualSourceNoncompact
open WP.Probability WP.V5.Stage1.GenusReindex WP.V5.Stage1.ActualEtaMatching
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.SharpCountMatching
open scoped _root_.Topology ENNReal

theorem joint_source_arbitrary_genus_actual_count_matching_and_spectrum :
    ∀ (gs ns : ℕ → ℕ) (c : ℝ) (_hc : 0 < c) (_hgs : Tendsto gs atTop atTop)
    (_hn : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c)),
    let hGraph := closed_source_graph_certificates (W₀)
    let μ (i : ℕ) := wpProbability (G₀) (gs i) (ns i)
    let N (i : ℕ) := sourcePositiveCount (W₀) hGraph (Y₀) (gs i) (ns i)
    let Ξ (i : ℕ) := sourceActualPoint (W₀) hGraph (Y₀) (gs i) (ns i)
    ∃ hE : ModelEnergyRange,
    (∀ t : ℝ, 0 ≤ t → t < 1/4 →
      (∀ᶠ i in atTop, Integrable (fun X => (N i t X).toReal) (μ i) ∧
        Integrable (fun X => |(N i t X).toReal - (pantsEnergyCount (H₀) X t:ℝ)|) (μ i)) ∧
      Tendsto (fun i => ∫ X, |(N i t X).toReal - (pantsEnergyCount (H₀) X t:ℝ)| ∂μ i) atTop (𝓝
        0)) ∧
    (∀ (d : ℕ) (t : Fin d → ActualOperator.LowEnergy),
      let E (i : ℕ) := {X : (G₀).Moduli (gs i) (ns i) (fun _ => 0) |
        (fun k => sourcePositiveCountNat (W₀) hGraph (Y₀) (gs i) (ns i) (t k).val (t
          k).property.2 X) ≠
          (fun k => pantsEnergyCount (H₀) X (t k).val)}
      (∀ i, MeasurableSet (E i)) ∧ Tendsto (fun i => (μ i).real (E i)) atTop (𝓝 0)) ∧
    MeanVagueLimit ActualOperator.LowEnergy μ Ξ (energyIntensity c hE) ∧
    ∃ hν : IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _ := hν; IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE)
          Q) ∧
        IsPoissonPointProcessLawAllFinite ActualOperator.LowEnergy (energyIntensity c hE) Q ∧
        LawConverges μ Ξ Q id ∧
        LawConverges μ (fun i => sourceActualGap (W₀) hGraph (gs i) (ns i)) Q firstGap :=
  source_arbitrary_genus_actual_count_matching_and_spectrum G₀ H₀ U₀ B₀ W₀ (markedBoundarySource
    J₀) Y₀ X₀ Λ₀ normalizedHuangBump T₀ AC₀ K₀ μ₀ R₀

end WP.V5.Task2.CriticalMoving.Wrappers

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open NormalQuadraticWaist
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.ActualPrefix
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.CriticalActualGap
open Real Filter Polynomial MeasureTheory Set Asymptotics
open scoped _root_.Topology ENNReal

theorem joint_actual_source_physical_gap_tail_bound :
    ∀ (n : ℕ → ℕ) (_hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (_hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (_hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (χ : ℝ → ℝ) (_hχ : IsMomentCutoff χ),
    ∃ ρ C K : ℝ, 0 < ρ ∧ 0 < C ∧ 0 < K ∧ ∀ᶠ g in atTop,
      ∀ v ∈ Icc ((cuspScale g (n g))^2) (1/4:ℝ),
        let N (X : (G₀).Moduli g (n g) (fun _=>0)) := (sourcePositiveCount (W₀) (γ₀) (Y₀) g (n
          g) (1/4-v) X).toReal
        let μ := wpProbability (G₀) g (n g)
        Integrable N μ ∧
        μ.real {X | v ≤ 1/4-sourceActualGap (W₀) (γ₀) g (n g) X} ≤ (∫ X,N X ∂μ) ∧
        (∫ X,N X ∂μ) ≤ K*(cuspScale g (n g))^2/v+C*(g:ℝ)^(-ρ) :=
  actual_source_physical_gap_tail_bound G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) γ₀ Y₀ X₀ Λ₀
    normalizedHuangBump SchulzeExact.literalNormalSourceFamily
      NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
        WP.Topology.PlanarRegions.classics

end WP.V5.Spectral.ActualMeanCorrection

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open NormalQuadraticWaist
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.ActualPrefix
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.CriticalActualGap
open Real Filter Polynomial MeasureTheory Set Asymptotics
open scoped _root_.Topology ENNReal

theorem joint_actual_source_physical_cutoff_mean_uniform :
    ∀ (n : ℕ → ℕ) (_hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (_hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (_hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (χ : ℝ → ℝ) (_hχ : IsMomentCutoff χ),
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ g in atTop,
      ∀ v ∈ Icc ((cuspScale g (n g))^2) (1/4:ℝ),
        Integrable (fun X => exceptionalStatistic (X₀) normalizedHuangBump X (fun x =>
          x*actualMovingTraceXi normalizedHuangBump χ (sqrt v) x))
          (wpProbability (G₀) g (n g)) ∧
        |expectedExceptionalStatistic (G₀) (X₀) normalizedHuangBump g (n g) (fun x =>
          x*actualMovingTraceXi normalizedHuangBump χ (sqrt v) x)-
          ((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*(∫ y in Ioi (0:ℝ), χ (edgeProfile y/v))| ≤
            C*(g:ℝ)^(-ρ) :=
  actual_source_physical_cutoff_mean_uniform G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) X₀ Λ₀
    normalizedHuangBump SchulzeExact.literalNormalSourceFamily
      NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
        WP.Topology.PlanarRegions.classics

end WP.V5.Spectral.ActualMeanCorrection

namespace WP.V5.Stage1.LocalizedLowerCount

open Set MeasureTheory Filter WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.FunnelLongWaist WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.GenusReindex
open WP.V5.Spectral.FunnelEnergyProof
open scoped ENNReal _root_.Topology

theorem joint_literal_localized_lower_count_probability :
    ∀ (gs ns : ℕ → ℕ) (c : ℝ) (_hreg : CriticalRegime gs ns c)
    (t eta : ℝ) (_heta : 0 < eta) (_hetat : eta < t) (_ht : t < 1 / 4),
    Tendsto (fun i => (wpProbability (G₀) (gs i) (ns i))
      {X | (literalPantsEnergyCount (H₀) X (t - eta) : ENNReal) ≤
        sourcePositiveCount (W₀) (closed_source_graph_certificates (W₀)) (Y₀) (gs i) (ns i) t X})
      atTop (𝓝 1) :=
  literal_localized_lower_count_probability J₀ T₀ AC₀ K₀ μ₀ Y₀

end WP.V5.Stage1.LocalizedLowerCount
