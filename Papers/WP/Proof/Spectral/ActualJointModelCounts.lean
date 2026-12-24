import Papers.WP.Proof.Critical.PantsEnergy.Whole
import Papers.WP.Proof.Critical.PantsUI.Moments
import Papers.WP.Proof.Critical.PantsUI.Tails
import Papers.WP.Proof.Critical.ModelCountUI.SmallWaist
import Papers.WP.Proof.Critical.ModelCountUI.Whole
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalResidualRanks
import Papers.WP.Proof.Spectral.CriticalMatching.UniformCuspidalExclusion.Source
import Papers.WP.Proof.Spectral.CriticalMatching.PositiveCuspZeroDensity.PrefixMean
import Papers.WP.Proof.Spectral.CriticalMatching.GapPhaseDiagram
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryStatements
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalOrthogonal

/-! WP model counts, residual exhaustion, the gap law and the nonstar cut bound. -/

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

namespace WP.V5.Stage1.PantsEnergy

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.GoodPantsLowerCount
open scoped _root_.Topology NNReal ENNReal

theorem joint_original_literal_waist_energy_PPP :
    ∀ (c : ℝ) (_hc : 0<c) (n : ℕ→ℕ)
    (_hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c)),
    ∃ hE : ModelEnergyRange, ∃ hν : IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Ξ : (g : ℕ) → (G₀).Moduli g (n g) (fun _ => 0) → PointMeasure ActualOperator.LowEnergy,
        (∀ g X,(Ξ g X).toMeasure=
          Measure.sum (fun γ : {γ : (H₀).Primitive g (n g) X //
            ∃U : Finset (Fin (n g)),(H₀).planarSide γ=some U ∧ U.card=2} =>
            Measure.dirac (waistToEnergy hE ⟨(H₀).length γ.val,(H₀).length_pos γ.val⟩))) ∧
        (∀ g X,(Ξ g X).toMeasure {⟨0,by norm_num⟩}=0) ∧
        (∀ g,AEMeasurable (Ξ g) (wpProbability (G₀) g (n g))) ∧
        (let _ := hν
         ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
           IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q ∧
           LawConverges (fun g => wpProbability (G₀) g (n g)) Ξ Q id) :=
  original_literal_waist_energy_PPP H₀ A₀ T₀ AC₀ K₀ μ₀ R₀

end WP.V5.Stage1.PantsEnergy

namespace WP.V5.Stage1.PantsUI

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical WP.V5.Stage1.PantsTrimming
open scoped _root_.Topology ENNReal

theorem joint_full_pants_second_moment_tendsto :
    ∀ (L : ℝ) (_hL : 0≤L) (c : ℝ) (_hc : 0<c) (n : ℕ→ℕ)
    (_hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c)),
    Tendsto (fun g => ∫⁻X : (G₀).Moduli g (n g) (fun _ => 0),
      ((H₀).pantsCount X L:ℝ≥0∞)^2 ∂wpProbability (G₀) g (n g)) atTop
      (𝓝 (ENNReal.ofReal (mass c L+(mass c L)^2))) :=
  full_pants_second_moment_tendsto A₀ T₀ AC₀ K₀ μ₀

end WP.V5.Stage1.PantsUI

namespace WP.V5.Stage1.PantsUI

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical WP.V5.Stage1.PantsTrimming
open scoped _root_.Topology ENNReal

theorem joint_full_pants_second_moment_uniform_bound :
    ∀ (L : ℝ) (_hL : 0≤L) (c : ℝ) (_hc : 0<c),
    ∃ B : ℝ,0<B ∧ ∀n : ℕ→ℕ,
      Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∀ᶠg in atTop,(∫⁻X : (G₀).Moduli g (n g) (fun _ => 0),
        ((H₀).pantsCount X L:ℝ≥0∞)^2 ∂wpProbability (G₀) g (n g)) ≤ ENNReal.ofReal B :=
  full_pants_second_moment_uniform_bound A₀ T₀ AC₀ K₀ μ₀

end WP.V5.Stage1.PantsUI

namespace WP.V5.Stage1.PantsUI

open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.PantsTrimming WP.V5.Stage1.PantsEnergy
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology ENNReal

theorem joint_literal_energy_counts_asymptotic_uniform_integrability :
    ∀ (t : ℝ) (_ht : t<1/4)
    (c : ℝ) (_hc : 0<c) (ε : ℝ) (_hε : 0<ε),
    ∃ K0 : ℕ,∀n : ℕ→ℕ,
      Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∀ᶠg in atTop,∀a : ℝ,a≤t → ∀K : ℕ,K0≤K →
        (Measurable (fun X : (G₀).Moduli g (n g) (fun _ => 0) => pantsEnergyCount (H₀) X a)) ∧
        (∫⁻X : (G₀).Moduli g (n g) (fun _ => 0),
          if K<pantsEnergyCount (H₀) X a then (pantsEnergyCount (H₀) X a:ℝ≥0∞) else 0
          ∂wpProbability (G₀) g (n g)) ≤ ENNReal.ofReal ε :=
  literal_energy_counts_asymptotic_uniform_integrability A₀ T₀ AC₀ K₀ μ₀

end WP.V5.Stage1.PantsUI

namespace WP.V5.Stage1.ModelCountUI

open Set MeasureTheory Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.PantsTrimming
open scoped ENNReal _root_.Topology

theorem joint_original_small_waist_expected_quadratic :
    ∀ (c : ℝ) (_hc : 0 ≤ c),
    ∃ C : ℝ,0 < C ∧ ∀n : ℕ→ℕ,
      Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∀d : ℝ,0 ≤ d → d ≤ 1 → ∀ᶠg in atTop,
        (∫⁻X : (G₀).Moduli g (n g) (fun _ => 0),((H₀).pantsCount X d:ℝ≥0∞)
          ∂wpProbability (G₀) g (n g)) ≤ ENNReal.ofReal (C*d^2) :=
  original_small_waist_expected_quadratic T₀ μ₀

end WP.V5.Stage1.ModelCountUI

namespace WP.V5.Stage1.ModelCountUI

open MeasureTheory Set Filter TopologicalSpace
open WP.Probability WP.RandomGeometry WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology NNReal ENNReal

theorem joint_original_literal_model_count_laws :
    ∀ (c : ℝ) (_hc : 0 < c) (n : ℕ→ℕ)
    (_hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c)),
    ∃ hE : ModelEnergyRange,∃ hnu : IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _ := hnu
         IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q) ∧
        ∀ t : ActualOperator.LowEnergy,
          LawConverges (fun g => wpProbability (G₀) g (n g))
            (fun _ X => (pantsEnergyCount (H₀) X t.val:ℝ)) Q
            (fun ξ : PointMeasure ActualOperator.LowEnergy => (ξ.toMeasure (Iic t)).toReal) :=
  original_literal_model_count_laws H₀ A₀ T₀ AC₀ K₀ μ₀ R₀

end WP.V5.Stage1.ModelCountUI

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry
open WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.UniformCuspidalExclusion
open scoped ENNReal _root_.Topology

theorem joint_original_critical_initial_ranks_are_residual :
    ∀ (gs ns : ℕ → ℕ)
    (c : ℝ) (_hc : 0 < c) (_hgs : Tendsto gs atTop atTop)
    (_hn : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c)) (j : ℕ),
    let hGraph := closed_source_graph_certificates (W₀)
    ∃ E : ∀ i, Set ((G₀).Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability (G₀) (gs i) (ns i) (E i)) atTop (𝓝 1) ∧
      ∀ i X, X ∈ E i →
        ∃ (hs : WP.Stable (gs i) (ns i)) (t : ActualOperator.LowEnergy),
          originalCriticalEnergy (X₀) X j ≤ t.val ∧
          (∀ k ≤ j, ∃ ell, (X₀).positiveEigenvalue X (k+1) = some ell ∧ ell ≤ t.val) ∧
          sourceCuspWindow (W₀) hGraph (gs i) (ns i) t.val X = 0 ∧
          ∀ e : ActualOperator.LowEnergy, 0 < e.val → e.val ≤ t.val →
            eigenspace (ActualOperator.laplacian (sourceLift (W₀) (gs i) (ns i) hs X).group
              (hGraph (gs i) (ns i) hs X)) e.val =
            Cusps.residualEigenspace ((literalCuspData (W₀) hGraph).atlas (gs i) (ns i) hs X)
              (hGraph (gs i) (ns i) hs X) e.val :=
  original_critical_initial_ranks_are_residual G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) Y₀ X₀ Λ₀
    normalizedHuangBump T₀ AC₀ K₀ μ₀ R₀

end WP.V5.Task2.CriticalMoving.Wrappers

namespace WP.V5.Stage1.UniformCuspidalExclusion

open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Stage1.HuangPrefixCDF
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal _root_.Topology
open WP.V5.Stage1.SharpCountMatching WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical WP.Probability WP.V5.Stage1.ActualEtaMatching WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.BudgetedCuspidalExclusion WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.EnergyIncrement WP.V5.Stage1.PantsEnergy
open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.PositiveCuspZeroDensity
open WP.V5.Stage1.CriticalActualGap WP.V5.Stage1.CriticalSplit WP.V5.Stage1.CriticalMatching
open WP.V5.Task2.CriticalMoving.PartialSpectral

theorem joint_source_uniform_actual_cuspidal_exclusion :
    UniformCuspidalExclusionTarget (B₀) (literalFamily (W₀) (closed_source_graph_certificates
      W₀)) (literalCuspData (W₀) (closed_source_graph_certificates W₀))
      (Y₀).uniformRegularity :=
  source_uniform_actual_cuspidal_exclusion G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    (closed_source_graph_certificates W₀) Y₀ X₀ Λ₀ normalizedHuangBump
      SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
        WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
          FunnelLongWaist.literalFunnelFamily T₀ AC₀ K₀ μ₀
            FunnelEnergyProof.actual_model_energy_range

end WP.V5.Stage1.UniformCuspidalExclusion

namespace WP.V5.Stage1.PositiveCuspZeroDensity

open Set Filter MeasureTheory WP.External
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.ActualTraceReview WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.ActualDomination
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount
open scoped ENNReal _root_.Topology

theorem joint_actual_positive_cusp_zero_density_prefix_mean :
    ∀ (n:ℕ→ℕ)
    (_hnpos:∀ᶠg in atTop,1≤n g)
    (_hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 0))
    (t:ℝ)(_ht0:0<t)(_ht4:t<1/4),
    (∀ᶠg in atTop,Integrable (fun X:(G₀).Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCount (W₀) (closed_source_graph_certificates W₀) (Y₀) g (n g) t X).toReal)
        (wpProbability (G₀) g (n g))) ∧
    Tendsto (fun g=>∫⁻X:(G₀).Moduli g (n g) (fun _=>0),
      sourcePositiveCount (W₀) (closed_source_graph_certificates W₀) (Y₀) g (n g) t X
        ∂wpProbability (G₀) g (n g)) atTop (𝓝 0) :=
  actual_positive_cusp_zero_density_prefix_mean G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    (closed_source_graph_certificates W₀) X₀ Λ₀ Y₀ normalizedHuangBump

end WP.V5.Stage1.PositiveCuspZeroDensity

namespace WP.V5.Stage1.GapPhaseDiagram

open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.ActualTraceReview
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.PositiveCuspZeroDensity
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Spectral.SourceEigenfunctionRealization WP.Probability
open WP.V5.Stage1.CriticalActualGap WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.UniformCuspidalExclusion WP.V5.Stage1.GenusReindex
open WP.V5.Stage1.SupercriticalActualRates
open WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.FunnelEnergyProof
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

theorem joint_actual_zero_density_gap_quarter :
    ∀ (n : ℕ → ℕ) (_hPos : ∀ᶠ g in atTop, 1 ≤ n g)
    (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 0)),
    GapConverges (W₀) (closed_source_graph_certificates W₀) id n (1/4) :=
  actual_zero_density_gap_quarter U₀ B₀ W₀ (markedBoundarySource J₀)
    (closed_source_graph_certificates W₀) Y₀ X₀ Λ₀ normalizedHuangBump

end WP.V5.Stage1.GapPhaseDiagram

namespace WP.V5.Stage1.GapPhaseDiagram

open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.ActualTraceReview
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.PositiveCuspZeroDensity
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Spectral.SourceEigenfunctionRealization WP.Probability
open WP.V5.Stage1.CriticalActualGap WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.UniformCuspidalExclusion WP.V5.Stage1.GenusReindex
open WP.V5.Stage1.SupercriticalActualRates
open WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.FunnelEnergyProof
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

theorem joint_original_actual_gap_phase_diagram :
    ∀ (n : ℕ → ℕ) (_hPos : ∀ g, 1 ≤ n g),
    let r := fun g : ℕ => (n g:ℝ)/Real.sqrt g
    ∃ hE : ModelEnergyRange,
      (GapConverges (W₀) (closed_source_graph_certificates W₀) id n (1/4) ↔ Tendsto r atTop (𝓝
        0)) ∧
      (GapConverges (W₀) (closed_source_graph_certificates W₀) id n 0 ↔ Tendsto r atTop atTop) ∧
      (∀ c : ℝ, 0 < c → Tendsto r atTop (𝓝 c) →
        ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
          LawConverges (fun g => wpProbability (G₀) g (n g))
            (fun g => sourceActualGap (W₀) (closed_source_graph_certificates W₀) g (n g)) Q
              firstGap ∧
          (Q : Measure _) {ξ | 0 < firstGap ξ ∧ firstGap ξ < 1/4} = 1 ∧
          (∀ t : ℝ, 0 ≤ t → t < 1/4 → (Q : Measure _) {ξ | t < firstGap ξ} =
            ENNReal.ofReal (Real.exp (-((energyIntensity c hE)
              {e : ActualOperator.LowEnergy | e.val ≤ t}).toReal))) ∧
          (∀ s : ℝ, 0 ≤ s → (Q : Measure _) {ξ | modelEnergy s < firstGap ξ} =
            ENNReal.ofReal (Real.exp (-(c^2/(4*Real.pi^2)*(Real.cosh (s/2)-1))))) ∧
          (∀ a : ℝ, ¬ ∀ᵐ ξ ∂(Q : Measure _), firstGap ξ = a)) ∧
      ∀ a : ℝ, 0 < a → a < 1/4 → ¬ GapConverges (W₀) (closed_source_graph_certificates W₀) id n
        a :=
  original_actual_gap_phase_diagram G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    (closed_source_graph_certificates W₀) Y₀ X₀ Λ₀ normalizedHuangBump
      SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
        WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
          FunnelLongWaist.literalFunnelFamily T₀ AC₀ K₀ μ₀ R₀

end WP.V5.Stage1.GapPhaseDiagram

namespace WP.V5.Task2.ShortCurves

open WP.External MeasureTheory Filter Set
open scoped _root_.Topology BigOperators ENNReal

theorem joint_nonstar_cut_explicit_rate :
    ∀ (r : ℕ) (k : Fin r → ℕ) (_hk : ∀ i, 2 ≤ k i)
    (lo hi : Fin r → ℝ) (_hlo : ∀ i, 0 ≤ lo i) (_hhi : ∀ i, lo i ≤ hi i),
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop →
      ∀ᶠ g : ℕ in atTop, ∀ hg : 2 ≤ g,
        ∀ o : WP.RandomGeometry.GeneralPlanarRemainderOrbit (T₀) g (n g) r k,
          let a := WP.RandomGeometry.generalPlanarOrbitCusps (T₀) (by omega : 1 ≤ g) o.val
          let d := WP.RandomGeometry.generalPlanarOrbitDegree (T₀) (by omega : 1 ≤ g) o.val
          let x := WP.RandomGeometry.primitiveSaddleX g (n g)
          let B := (n g : ℝ) ^ ((d : ℤ) - (r : ℤ)) * x ^ (a - d - r)
          WP.RandomGeometry.generalPlanarRemainderMomentTerm (T₀) o
            (WP.RandomGeometry.generalPlanarStarScaledWindows r
              (WP.RandomGeometry.primitivePlanarEffectiveScale g (n g)) lo hi) ≤ C₁ * B ∧
          C₁ * B ≤ C₂ / (n g : ℝ) :=
  nonstar_cut_explicit_rate T₀ μ₀

end WP.V5.Task2.ShortCurves
