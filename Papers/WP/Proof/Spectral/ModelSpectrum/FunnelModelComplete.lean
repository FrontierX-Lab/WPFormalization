import Papers.WP.Proof.Spectral.ModelSpectrum.SourceFunnelSpectrumFamily
import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.EnergyWindow

/-! One OWN assembled source conjunction, reusing existing exact actual
spectral, Poincare and scalar results. No additional field or ordinary leaf. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
namespace WP.V5.Spectral.FunnelSpectrumComplete
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.HeckePoincareProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open MeasureTheory Set Filter

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- Full original model spectrum conjunction, with the ACTUAL uniformizing
surface Poincare critical exponent, SAME actual closed operator/full
multiplicity and the actual bottom's continuous zero extension. -/
theorem source_all_funnel_model_spectrum
    (D : ClassicalBorderedSlices W0) (F : ActualFunnelFamily) (hs : WP.Stable 0 3) :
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
  have heq (t : ℝ) (ht : t ∈ Ici 0) :
      (if hp : 0 < t then actualFunnelEnergy F ⟨t, hp⟩ else 0) = modelEnergy t := by
    by_cases hp : 0 < t
    · rw [dite_eq_left hp]
      exact actual_funnel_spectral_bottom F ⟨t, hp⟩
    · have hzero : t = 0 := le_antisymm (le_of_not_gt hp) ht
      subst t
      rw [dite_eq_right (by simp), modelEnergy_at_zero]
  refine ⟨?_, modelEnergy_continuousOn.congr heq, by simp, ?_⟩
  · intro s
    obtain ⟨hbeta, hb, heig, hmult, hunique, hmeasure⟩ := source_all_funnel_spectra D F hs s
    refine ⟨hbeta, ?_, hb, ?_, heig, hmult, hunique, hmeasure⟩
    · rw [actual_waist_surface_exponent, hbeta]
      rfl
    · rw [actual_waist_surface_exponent]
      exact hecke_exponent_estimates.2.2.2.1 _ (source_waist_parameter_gt_two s.val s.property)
  · apply modelEnergy_tendsto_quarter.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (heq t ht.le).symm

end WP.V5.Spectral.FunnelSpectrumComplete
