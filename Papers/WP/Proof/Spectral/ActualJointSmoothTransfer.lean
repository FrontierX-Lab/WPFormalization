import Papers.WP.Proof.Spectral.Huang.ModelDistribution.LiteralContour
import Papers.WP.Proof.Spectral.Huang.Critical.ActualSharpEnvelopeMoment
import Papers.WP.Proof.Spectral.Huang.CriticalKernel.CriticalKernelComplete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Count
import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.Complete
import Papers.WP.Proof.Spectral.Funnel.OrientedOrbital.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Polynomial
import Papers.WP.Proof.Spectral.FixedEnergy.CompactLowCount
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Continuous
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Complete
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Pointwise compressed and retained bounds with the first moment at a common cutoff. -/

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

namespace WP.V5.Spectral.CriticalMeanProof

open WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open SharpFirstMoment DetectorProof CriticalCountProof Filter MeasureTheory Set Real
open scoped _root_.Topology

/-- The same cutoff controls the first moment and both errors on each physical surface. -/
theorem joint_compact_spectral_transfer :
    ∃ (d : HuangPolynomialData (G₀) (H₀) (U₀) normalizedHuangBump) (I J bf : ℝ),
      FirstMomentTarget (G₀) (H₀) (U₀) normalizedHuangBump d I J bf ∧
      (∀ M : ℝ, 0 < M → ∀ᶠ g : ℕ in atTop, ∀ n Q : ℕ, 1 ≤ n → 1 ≤ Q →
        (n + 1 : ℝ) ≤ M * Real.sqrt g → ∃ hg : 3 ≤ g,
          (∫ X, actualTrace (U₀) (B₀) (W₀) g n (by unfold WP.Stable; omega)
            X normalizedHuangBump Q 1 d.length ∂wpProbability (G₀) g n) ≤
              firstMomentConstant normalizedHuangBump I bf * ((g : ℝ) + (n : ℝ) * Q)) ∧
      ∀ (g n Q : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q)
        (X : (G₀).Moduli g n (fun _ => 0)) (ψ : ℝ → ℝ), ExceptionalTest ψ →
        ∀ (p : Polynomial ℝ) (δ : ℝ), 0 ≤ δ →
          (∀ x ∈ Icc 0 (huangMultiplierA normalizedHuangBump), |p.eval x - testQuotient ψ x| ≤
            δ) →
          let hs : WP.Stable g n := by unfold WP.Stable; omega
          let b := normalizedHuangBump
          let T := actualTrace (U₀) (B₀) (W₀) g n hs X b Q 1 d.length
          let P := actualRemovedTrace (U₀) (B₀) (W₀) g n hs X b Q p d.length
          let V := smoothRemovedTrace (U₀) (B₀) (W₀) (X₀) (Λ₀) g n hs X b d.length Q ψ
          0 ≤ T ∧ |V - P| ≤ δ * T ∧
          ∀ ε F : ℝ, 0 < ε → ε < 1 / 4 → 0 ≤ F → (∀ x, |ψ x| ≤ F) →
            (∀ e : ℝ, 0 < e → e < 1 / 4 → 1 / 4 - ε < e → ψ (exceptionalMultiplier b e) = 0) →
            let loss := F * exp (-(2 * sqrt ε * d.length) * (Q : ℝ)) *
              (huangPositiveCount (X₀) X (1 / 4 - ε) : ℝ)
            |exceptionalStatistic (X₀) b X ψ - V| ≤ loss ∧
            |exceptionalStatistic (X₀) b X ψ - P| ≤ loss + δ * T := by
  obtain ⟨d, I, J, bf, hfirst, hm⟩ :=
    actual_critical_envelope_sharp_first_moment G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
      normalizedHuangBump
  refine ⟨d, I, J, bf, hfirst, ?_, ?_⟩
  · intro M hM
    filter_upwards [hm M hM] with g hg n Q hn hQ hcrit
    obtain ⟨h, hbound, _⟩ := hg n Q hn hQ hcrit
    exact ⟨h, hbound.2⟩
  intro g n Q hg hn hQ X ψ hψ p δ hδ herr
  obtain ⟨hpos, hcomp⟩ := smooth_compression_domination G₀ H₀ U₀ B₀ W₀ X₀ Λ₀
    normalizedHuangBump d (testQuotient ψ) (testQuotient_exceptional ψ hψ) g n Q hg hn hQ X
  have hp := hcomp p δ hδ herr
  rw [testQuotient_cancel ψ hψ] at hp
  refine ⟨hpos, hp, ?_⟩
  intro ε F hε he hF hbound hw
  have ht := actual_retained_trace_loss U₀ B₀ W₀ X₀ Λ₀ g n Q hg hn hQ X normalizedHuangBump
    d.length ε F d.length_ge_one hε he hF ψ hbound hw
  exact ⟨ht, (abs_sub_le _ _ _).trans (add_le_add ht hp)⟩

end WP.V5.Spectral.CriticalMeanProof
