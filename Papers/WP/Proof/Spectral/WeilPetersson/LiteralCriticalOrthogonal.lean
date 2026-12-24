import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional

/-! The total and split laws on the same closed operator and cusp atlas.
The normalized Eisenstein comparison applies to every such family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z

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

/-- The same total and split point-process limits on the closed source
operator. Every supplied normalized Eisenstein family has exactly its
actual residual spectral measure, including all multiplicities. -/
theorem literal_critical_orthogonal_spectrum
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (R : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (b : HuangBump) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    :
    let hGraph := closed_source_graph_certificates W
    ∃ hE : ModelEnergyRange,
      Measurable (waistToEnergy hE) ∧
      (∀ s : Waist, (waistToEnergy hE s).val = actualFunnelEnergy literalFunnelFamily s) ∧
      (∀ c : ℝ, 0 < c → ∃ hnu : IsFiniteMeasureOnCompacts (energyIntensity c hE),
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i)),
          CriticalRegime gs ns c →
            JoinedCriticalConclusion (literalSequence W hGraph gs ns hs)
              (sequenceTotalCertificates W hGraph R gs ns hs) (sequenceCuspData W hGraph gs ns hs)
              (sequenceSplitCertificates W hGraph R gs ns hs) c hE hnu) ∧
      UniformCuspidalExclusionTarget B (literalFamily W hGraph) (literalCuspData W hGraph)
        R.uniformRegularity ∧
      ∀ (E : SourceEisensteinFamily W hGraph), SourceEisensteinIdentification W hGraph E →
        ∀ g n (X : G.Moduli g n (fun _ => 0)),
          (actualResidualPoint W hGraph R g n X).toMeasure = sourceEisensteinResidueMeasure W hGraph E g n X := by
  dsimp only
  refine ⟨actual_model_energy_range, ?_⟩
  obtain ⟨hMeasurable, hcritical, hcuspidal⟩ := source_actual_critical_orthogonal_spectrum
    G H A B W D (closed_source_graph_certificates W) R S RH b
    SchulzeExact.literalNormalSourceFamily literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics literalFunnelFamily
    T AC Cuts MI RG actual_model_energy_range
  refine ⟨hMeasurable, critical_waist_energy_eq_closed_bottom, ?_, hcuspidal, ?_⟩
  · intro c hc
    obtain ⟨hnu, hlimit⟩ := hcritical c hc
    refine ⟨hnu, ?_⟩
    intro gs ns hs hreg
    apply hlimit gs ns hs hreg
    filter_upwards [sequence_cusps_positive gs ns c hc hreg.2.2] with i hi
    intro X
    exact actual_source_cusp_not_compact W (gs i) (ns i) (hs i) X (by omega)
  · intro E hEi g n X
    exact source_actual_residual_point_eq_eisenstein_measure W (closed_source_graph_certificates W)
      R E hEi g n X

end WP.V5.Task2.CriticalMoving.Wrappers
