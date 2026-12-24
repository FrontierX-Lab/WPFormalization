import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningActualFiniteCutM1
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ActualSourceBVCheegerLower
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization

/-! The supercritical spectral process and gap on the canonical WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.DenseGeometry WP.RandomGeometry WP.Probability

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1

open WP.V5.Stage1.SupercriticalActualRates WP.V5.Task2.CriticalMoving.Next
open WP.Spectral.RelativeGeodesic WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.ActualPointProcessMatching

local notation "P₀" => actualPsiTheory
  (Cutting.actual_boundary_from_three.mpr Sparse.Cubic.geometric_higher)
open WP.V5.EndpointWaists WP.V5.EndpointCuts
local notation "R₀" => actual_joint_spectral_regularity

set_option maxHeartbeats 4600000 in
-- The measured family and its ranked realization use the same dependent WP source.
/-- The full supercritical spectral process on the original Weil–Petersson family. -/
theorem actual_theorem_17_1
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    (∃ hν : IsFiniteMeasureOnCompacts supercriticalIntensity,
      letI := hν
      ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLawAllFinite ℝ≥0 supercriticalIntensity Q ∧
        LawConverges (fun i => wpProbability G₀ (gs i) (ns i))
          (fun i => sourceDenseSpectrumPointAg W₀ γ₀ R₀ (gs i) (ns i)) Q id) ∧
    (∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => wpProbability G₀ (gs i) (ns i)
        {X | t < supercriticalScale P₀ (gs i) (ns i) * sourceActualGap W₀ γ₀ (gs i) (ns i) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
    SourceBVCheegerRatioConverges W₀ γ₀ gs ns ∧
    (Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 0) →
      Tendsto (fun i => supercriticalScale P₀ (gs i) (ns i) /
        (Real.pi * (ns i : ℝ) / (2 * Real.sqrt (2 * (gs i : ℝ))))) atTop (𝓝 1)) := by
  obtain ⟨_, _, _, _, C, MI, _⟩ := actual_joint_wp_cut_source
  exact source_native_supercritical_spectrum_of_finite_cut_m1
    T₀ AC₀ (actualCanonicalWPCuts I₀ h₀) W₀ γ₀ R₀
    actualJointSpectralGeometry actualJointSpectralRealization C MI
    (actualCanonicalWPRestriction I₀ h₀) (sourceFiniteCutM1_actual A₀ T₀ AC₀)
    (sourceBVCheegerLowerComparison_actual W₀) gs ns hRegime

set_option maxHeartbeats 4600000 in
-- The measured family and its ranked realization use the same dependent WP source.
/-- The survival law and the ratio to the BV Cheeger constant on the same surfaces. -/
theorem actual_equation_17_3
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    (∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => wpProbability G₀ (gs i) (ns i)
        {X | t < supercriticalScale P₀ (gs i) (ns i) * sourceActualGap W₀ γ₀ (gs i) (ns i) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
      SourceBVCheegerRatioConverges W₀ γ₀ gs ns := by
  obtain ⟨_, _, _, _, C, MI, _⟩ := actual_joint_wp_cut_source
  exact source_supercritical_gap_and_BV_ratio_of_finite_cut_m1
    T₀ AC₀ (actualCanonicalWPCuts I₀ h₀) W₀ γ₀ R₀
    actualJointSpectralGeometry actualJointSpectralRealization C MI
    (actualCanonicalWPRestriction I₀ h₀) (sourceFiniteCutM1_actual A₀ T₀ AC₀)
    (sourceBVCheegerLowerComparison_actual W₀) gs ns hRegime

end WP.V5.GenuineChildCut
