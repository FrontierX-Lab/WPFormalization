import Papers.WP.Proof.Spectral.ModelSpectrum.OriginalFunnelModelSpectrum
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Spectrum of the literal funnel family supplied by the measured WP geometry. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
namespace WP.V5.Spectral.FunnelSpectrumComplete
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.HeckePoincareProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open MeasureTheory Set Filter

open WP.V5.GenuineChildCut WP.V5.Spectral.FunnelLongWaist

theorem actual_all_funnel_model_spectrum :
    let F := literalFunnelFamily
    (∀ s : Waist,
      let := F.discrete s
      let := F.free s
      let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
      let delta := surfaceCriticalExponent (sourceParabolicAtWaist s.val s.property)
      actualFunnelEnergy F s = modelEnergy s.val ∧
      actualFunnelEnergy F s = delta * (1 - delta) ∧
      (0 < actualFunnelEnergy F s ∧ actualFunnelEnergy F s < 1 / 4) ∧
      (1 / 2 < delta ∧ delta < 1) ∧
      PartialSpectral.IsEigenvalue Op (actualFunnelEnergy F s) ∧
      PartialSpectral.multiplicity Op (actualFunnelEnergy F s) = 1 ∧
      (∀ lam : ℝ, lam ≤ 1 / 4 →
        (PartialSpectral.IsEigenvalue Op lam ↔ lam = actualFunnelEnergy F s)) ∧
      PartialSpectral.positiveSubquarterMeasure Op = Measure.dirac (actualFunnelEnergy F s)) ∧
    ContinuousOn (fun t : ℝ => if ht : 0 < t then actualFunnelEnergy F ⟨t, ht⟩ else 0) (Ici 0) ∧
    (fun t : ℝ => if ht : 0 < t then actualFunnelEnergy F ⟨t, ht⟩ else 0) 0 = 0 ∧
    Tendsto (fun t : ℝ => if ht : 0 < t then actualFunnelEnergy F ⟨t, ht⟩ else 0)
      atTop (𝓝 (1 / 4 : ℝ)) := by
  obtain ⟨D, _⟩ := actual_joint_wp_cut_source.2.2.2.2.2.2.2
  exact source_all_funnel_model_spectrum D literalFunnelFamily (by decide)

end WP.V5.Spectral.FunnelSpectrumComplete
