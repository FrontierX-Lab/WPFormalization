import Papers.WP.Proof.Spectral.CriticalMatching.ActualCompactMean.CountTailBudget
import Papers.WP.Proof.Spectral.CriticalMatching.ActualEtaMatching.Source
import Papers.WP.Proof.Critical.PantsUI.Tails

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.ActualCompactMean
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

open WP.V5.Stage1.ActualEtaMatching WP.V5.Stage1.PantsEnergy

/-- Genuine actual finite-prefix UI, supplied by the true eta/L1 matching and
physical model second moments. No actual tail bound is a field. -/
theorem source_actual_prefix_count_tails {P:WP.PsiTheory}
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
    ∀ε:ℝ,0<ε→∃K0:ℕ,∀K:ℕ,K0≤K→∀ᶠg in atTop,
      (∫X:G.Moduli g (n g) (fun _=>0),
        if K<sourcePositiveCountNat W hGraph R g (n g) t ht4 X then
          (sourcePositiveCountNat W hGraph R g (n g) t ht4 X:ℝ) else 0
          ∂wpProbability G g (n g))≤ε:=by
  have hmatch:=source_actual_prefix_L1_matching G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI hE n c hc hn t ht0 ht4
  have hIN:∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCountNat W hGraph R g (n g) t ht4 X:ℝ)) (wpProbability G g (n g)):=by
    filter_upwards [hmatch.1] with g hg
    simpa only [sourcePositiveCountNat_real] using hg.1
  have hIZ:∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (pantsEnergyCount H X t:ℝ)) (wpProbability G g (n g)):=
    (literal_model_real_mean_tendsto T MI hE c hc.le n hn t ht4).1
  have hL1:Tendsto (fun g=>∫X:G.Moduli g (n g) (fun _=>0),
      |(sourcePositiveCountNat W hGraph R g (n g) t ht4 X:ℝ)-(pantsEnergyCount H X t:ℝ)|
        ∂wpProbability G g (n g)) atTop (𝓝 0):=by
    simpa only [sourcePositiveCountNat_real] using hmatch.2
  apply nat_count_tail_transfer (fun g=>wpProbability G g (n g))
    (fun g=>sourcePositiveCountNat W hGraph R g (n g) t ht4)
    (fun _ X=>pantsEnergyCount H X t)
    (fun g=>sourcePositiveCountNat_measurable W hGraph R g (n g) t ht4)
    (fun _=>pantsEnergyCount_measurable_below_quarter H t ht4) hIN hIZ hL1
  intro ε hε
  obtain ⟨K0,hK0⟩:=PantsUI.literal_energy_counts_asymptotic_uniform_integrability A.ambient T AC Cuts MI t ht4 c hc ε hε
  refine ⟨K0,?_⟩
  intro K hK
  filter_upwards [hK0 n hn] with g hg
  have hm:Measurable (fun X:G.Moduli g (n g) (fun _=>0)=>
      if K<pantsEnergyCount H X t then pantsEnergyCount H X t else 0):=
    (measurable_of_countable (fun j:ℕ=>if K<j then j else 0)).comp
      (pantsEnergyCount_measurable_below_quarter H t ht4)
  have he:(∫X:G.Moduli g (n g) (fun _=>0),
      if K<pantsEnergyCount H X t then (pantsEnergyCount H X t:ℝ) else 0 ∂wpProbability G g (n g))=
      (∫⁻X:G.Moduli g (n g) (fun _=>0),
        if K<pantsEnergyCount H X t then (pantsEnergyCount H X t:ENNReal) else 0 ∂wpProbability G g (n g)).toReal:=by
    have h:=real_nat_integral_eq_lintegral_toReal (wpProbability G g (n g)) _ hm
    simpa only [Nat.cast_ite,Nat.cast_zero] using h
  rw [he]
  have hreal:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg t le_rfl K hK).2
  rwa [ENNReal.toReal_ofReal hε.le] at hreal

end WP.V5.Stage1.ActualCompactMean
