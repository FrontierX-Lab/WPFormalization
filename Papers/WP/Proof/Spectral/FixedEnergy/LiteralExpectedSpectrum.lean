import Papers.WP.Proof.Spectral.FixedEnergy.ActualExpectedSpectrum
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional

/-! Equation (V.2) with the closed graph from each actual WP sample,
the physical funnel bottom, and a constructed smoothing test. -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.FunnelLongWaist
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open MeasureTheory Filter
open scoped _root_.Topology CompactlySupported

/-- The original normalized positive subquarter expectation, for every
compact continuous test on the half-open energy interval. The model is
the literal quotient by the two-parabolic group at each positive waist. -/
theorem literal_fixed_energy_expected_spectrum {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (hSuper : Tendsto (fun i => (n i : ℝ) / Real.sqrt (g i : ℝ)) atTop atTop)
    (hSub : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) atTop (𝓝 0))
    (f : C_c(ActualOperator.LowEnergy, ℝ)) :
    (∀ᶠ i in atTop, Integrable
      (fun X => actualPositiveEnergyTest W (closed_source_graph_certificates W)
        (g i) (n i) X f / ((n i : ℝ) ^ 2 / g i))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i => ∫ X, actualPositiveEnergyTest W (closed_source_graph_certificates W)
      (g i) (n i) X f / ((n i : ℝ) ^ 2 / g i) ∂wpProbability G (g i) (n i))
      atTop (𝓝 (∫ E, f E ∂fixedEnergyLimitMeasure literalFunnelFamily)) := by
  simpa only [fixedEnergyLimitMeasure_eq_intensity] using
    actual_fixed_energy_expected_spectrum G H A B W D S R (closed_source_graph_certificates W)
      SchulzeExact.literalNormalSourceFamily literal_core_geodesic_background
      WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
      normalizedHuangBump g n hg hSuper hSub f

end WP.V5.Stage1.FixedEnergy
