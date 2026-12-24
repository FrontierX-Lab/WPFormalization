import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.PhysicalPositiveMomentMean
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.SignedFixedPhysicalTrace
import Papers.WP.Proof.Coefficients.AdjacentBulkSecants
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Uniform physical moment estimates, including power zero, and the bulk secant bound. -/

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

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.HeckeScalarProof
open WP.V5.Spectral.HeckeProfileProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open Real Filter MeasureTheory Set Asymptotics
open scoped _root_.Topology

theorem joint_actual_source_physical_moment_cutoff_mean_uniform :
    ∀ (n : ℕ → ℕ) (_hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (_hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (_hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (χ : ℝ → ℝ) (_hχ : IsMomentCutoff χ) (p : ℝ) (_hp : 0 ≤ p),
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ g in atTop,
      ∀ t ∈ Icc ((cuspScale g (n g))^2) (1/4:ℝ),
        let μ := wpProbability (G₀) g (n g)
        let M (X : (G₀).Moduli g (n g) (fun _=>0)) :=
          physicalSpectralStatistic (X₀) X (fun d => d^p*χ (d/t))
        Integrable M μ ∧
        |(∫ X,M X ∂μ)-((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*
          (∫ y in Ioi (0:ℝ), (edgeProfile y)^p*χ (edgeProfile y/t))| ≤ C*(g:ℝ)^(-ρ) := by
  intro n hc hPos hLog χ hχ p hp
  rcases hp.eq_or_lt with h | h
  · subst p
    obtain ⟨ρ,C,hρ,hC,H⟩ := actual_source_physical_cutoff_mean_uniform
      G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) X₀ Λ₀ normalizedHuangBump
        SchulzeExact.literalNormalSourceFamily
          NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
            WP.Topology.PlanarRegions.classics
      n hc hPos hLog χ hχ
    refine ⟨ρ,C,hρ,hC,?_⟩
    filter_upwards [H,hPos] with g hg hpos
    intro t ht
    have ht₀ : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hpos) ht.1
    have hzero : χ 0 = 0 := hχ.2.2.1 0 (by norm_num)
    have eq (X : (G₀).Moduli g (n g) (fun _ => 0)) :=
      physicalSpectralStatistic_eq_trace X₀ X normalizedHuangBump χ hzero t ht₀
    simp only [Real.rpow_zero, one_mul, eq]
    exact hg t ht
  · exact actual_source_physical_positive_moment_cutoff_mean_uniform
      G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) X₀ Λ₀ normalizedHuangBump
        SchulzeExact.literalNormalSourceFamily
          NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
            WP.Topology.PlanarRegions.classics
      n hc hPos hLog χ hχ p h

end WP.V5.Spectral.ActualMeanCorrection

namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.HeckeScalarProof
open WP.V5.Spectral.HeckeProfileProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open Real Filter MeasureTheory Set Asymptotics
open scoped _root_.Topology

theorem joint_actual_source_signed_fixed_physical_trace_mean :
    ∀ (n : ℕ → ℕ) (_hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (_hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (_hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (φ : ℝ → ℝ) (_hφ : ContDiff ℝ (⊤:ℕ∞) φ)
    (_hZero : ∀ x, x < 1/2 ∨ 1 < x → φ x = 0) (L : ℝ) (_hL : 0 < L)
    (_hB : ∀ x, |φ x| ≤ L),
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ g in atTop,
      ∀ t ∈ Icc ((cuspScale g (n g))^2) (1:ℝ),
        let μ := wpProbability (G₀) g (n g)
        let Et (X : (G₀).Moduli g (n g) (fun _=>0)) := physicalSpectralStatistic (X₀) X (fun d
          => φ (d/t))
        let Ft (X : (G₀).Moduli g (n g) (fun _=>0)) :=
          physicalSpectralStatistic (X₀) X (fun d => physicalTraceEnvelope (d/t))
        Integrable Ft μ ∧ Integrable Et μ ∧
        |(∫ X,Et X ∂μ)-((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*
          (∫ y in Ioi (0:ℝ), φ (edgeProfile y/t))| ≤ C*(g:ℝ)^(-ρ) :=
  actual_source_signed_fixed_physical_trace_mean G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) X₀ Λ₀
    normalizedHuangBump SchulzeExact.literalNormalSourceFamily
      NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
        WP.Topology.PlanarRegions.classics

end WP.V5.Spectral.ActualMeanCorrection

namespace WP.Coefficients

open Set

theorem joint_adjacentLogRatio_full_bulk_secant_bound :
    ∃C:ℝ,0<C ∧∀g:ℕ,1≤g→∀k l:ℕ,1≤l→2*l≤k→k<3*g-2→
      |adjacentLogRatio jointTheory g k-Real.log (adjacentProfileQ ((k:ℝ)/g))| ≤
        C*(Real.sqrt g/l+(l:ℝ)/k) :=
  adjacentLogRatio_full_bulk_secant_bound jointTheory

end WP.Coefficients
