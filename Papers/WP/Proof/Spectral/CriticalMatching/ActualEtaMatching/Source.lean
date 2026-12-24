import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.JointCountEvents
import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.SharpMean
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon
import Papers.WP.Proof.Spectral.Huang.ActualEta.Identification

/-! Genuine source consumption of the separately proved actual eta identity.
The eta and model count matching conclusions are NOT input fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.ActualEtaMatching
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Stage1.HuangPrefixCDF
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal _root_.Topology


open WP.V5.Stage1.SharpCountMatching WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

/-- Exact original-source count consequence; all eta/upper/model/lower inputs are proved internally. -/
theorem source_actual_prefix_L1_matching {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)
    (FS:SchulzeExact.NormalSourceFamily)(BG:∀s:Waist,CoreGeodesicBackground s)
    (J:PlanarJordanClassics)(PC:PlanarRegionClassics)
    (F:ActualFunnelFamily)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A.ambient T)
    (Cuts:ActualCutRealizationData A.ambient T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (t:ℝ)(ht0:0 < t)(ht4:t<1/4) :
    (∀ᶠg in atTop,
      Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
        (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g)) ∧
      Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
        |(sourcePositiveCount W hGraph R g (n g) t X).toReal-(pantsEnergyCount H X t:ℝ)|)
        (wpProbability G g (n g))) ∧
    Tendsto (fun g=>∫X:G.Moduli g (n g) (fun _=>0),
      |(sourcePositiveCount W hGraph R g (n g) t X).toReal-(pantsEnergyCount H X t:ℝ)|
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  obtain ⟨p⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ := NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S RH b p
  have hEta:=WP.V5.Spectral.ActualEta.source_actual_exceptional_model_identification
    G H A b V B W D FS BG J PC
  change V.measureOnReal=physicalModelMultiplierMeasure b at hEta
  exact actual_prefix_L1_matching_of_actual_eta_identity G H A B W D hGraph R S RH b V hEta F T AC Cuts MI hE n c hc hn t ht0 ht4

/-- Exact original-source count consequence; all eta/upper/model/lower inputs are proved internally. -/
theorem source_actual_prefix_real_mean {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)
    (FS:SchulzeExact.NormalSourceFamily)(BG:∀s:Waist,CoreGeodesicBackground s)
    (J:PlanarJordanClassics)(PC:PlanarRegionClassics)
    (F:ActualFunnelFamily)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A.ambient T)
    (Cuts:ActualCutRealizationData A.ambient T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (t:ℝ)(ht0:0 < t)(ht4:t<1/4) :
    (∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g))) ∧
    Tendsto (fun g=>∫X:G.Moduli g (n g) (fun _=>0),
      (sourcePositiveCount W hGraph R g (n g) t X).toReal ∂wpProbability G g (n g)) atTop
      (𝓝 ((energyIntensity c hE {e:ActualOperator.LowEnergy|e.val≤t}).toReal)) := by
  obtain ⟨p⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ := NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S RH b p
  have hEta:=WP.V5.Spectral.ActualEta.source_actual_exceptional_model_identification
    G H A b V B W D FS BG J PC
  change V.measureOnReal=physicalModelMultiplierMeasure b at hEta
  exact actual_prefix_real_mean_tendsto_of_actual_eta_identity G H A B W D hGraph R S RH b V hEta F T AC Cuts MI hE n c hc hn t ht0 ht4

/-- Exact original-source count consequence; all eta/upper/model/lower inputs are proved internally. -/
theorem source_actual_prefix_count_matching {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)
    (FS:SchulzeExact.NormalSourceFamily)(BG:∀s:Waist,CoreGeodesicBackground s)
    (J:PlanarJordanClassics)(PC:PlanarRegionClassics)
    (F:ActualFunnelFamily)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A.ambient T)
    (Cuts:ActualCutRealizationData A.ambient T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (t:ℝ)(ht0:0 < t)(ht4:t<1/4) :
    (∀g,MeasurableSet {X:G.Moduli g (n g) (fun _=>0)|
      sourcePositiveCountNat W hGraph R g (n g) t ht4 X≠pantsEnergyCount H X t}) ∧
    Tendsto (fun g=>(wpProbability G g (n g)).real
      {X:G.Moduli g (n g) (fun _=>0)|sourcePositiveCountNat W hGraph R g (n g) t ht4 X≠
        pantsEnergyCount H X t}) atTop (𝓝 0) := by
  obtain ⟨p⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ := NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S RH b p
  have hEta:=WP.V5.Spectral.ActualEta.source_actual_exceptional_model_identification
    G H A b V B W D FS BG J PC
  change V.measureOnReal=physicalModelMultiplierMeasure b at hEta
  exact actual_prefix_count_mismatch_tendsto_zero_of_actual_eta_identity G H A B W D hGraph R S RH b V hEta F T AC Cuts MI hE n c hc hn t ht0 ht4

/-- Exact original-source count consequence; all eta/upper/model/lower inputs are proved internally. -/
theorem source_actual_finite_prefix_count_matching {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)
    (FS:SchulzeExact.NormalSourceFamily)(BG:∀s:Waist,CoreGeodesicBackground s)
    (J:PlanarJordanClassics)(PC:PlanarRegionClassics)
    (F:ActualFunnelFamily)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A.ambient T)
    (Cuts:ActualCutRealizationData A.ambient T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (d:ℕ)(t:Fin d→Ioo (0:ℝ) (1/4)) :
    (∀g,MeasurableSet {X:G.Moduli g (n g) (fun _=>0)|
      (fun i=>sourcePositiveCountNat W hGraph R g (n g) (t i).val (t i).property.2 X)≠
        (fun i=>pantsEnergyCount H X (t i).val)}) ∧
    Tendsto (fun g=>(wpProbability G g (n g)).real
      {X:G.Moduli g (n g) (fun _=>0)|
        (fun i=>sourcePositiveCountNat W hGraph R g (n g) (t i).val (t i).property.2 X)≠
          (fun i=>pantsEnergyCount H X (t i).val)}) atTop (𝓝 0) := by
  obtain ⟨p⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ := NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S RH b p
  have hEta:=WP.V5.Spectral.ActualEta.source_actual_exceptional_model_identification
    G H A b V B W D FS BG J PC
  change V.measureOnReal=physicalModelMultiplierMeasure b at hEta
  exact actual_finite_prefix_count_mismatch_tendsto_zero_of_actual_eta_identity G H A B W D hGraph R S RH b V hEta F T AC Cuts MI hE n c hc hn d t

end WP.V5.Stage1.ActualEtaMatching
