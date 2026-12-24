import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.ActualMatching

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.SharpCountMatching
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Stage1.HuangPrefixCDF
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal _root_.Topology


/-- Sharp real first moment for the SAME actual positive spectrum; obtained
from the already proved coupled L1 estimate and true model mean. -/
theorem actual_prefix_real_mean_tendsto_of_actual_eta_identity {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)(V:ActualExceptionalRealization G H A b)
    (hEta:V.measureOnReal=physicalModelMultiplierMeasure b)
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
  obtain ⟨hI,hL1⟩:=actual_prefix_L1_matching_of_actual_eta_identity G H A B W D hGraph R S RH b V hEta F T AC Cuts MI hE n c hc hn t ht0 ht4
  obtain ⟨hZI,hZM⟩:=literal_model_real_mean_tendsto T MI hE c hc.le n hn t ht4
  refine ⟨hI.mono fun _ hg=>hg.1,?_⟩
  have hb:∀ᶠg in atTop,
      |(∫X:G.Moduli g (n g) (fun _=>0),
        (sourcePositiveCount W hGraph R g (n g) t X).toReal ∂wpProbability G g (n g))-
        (∫X:G.Moduli g (n g) (fun _=>0),(pantsEnergyCount H X t:ℝ) ∂wpProbability G g (n g))|≤
      ∫X:G.Moduli g (n g) (fun _=>0),
        |(sourcePositiveCount W hGraph R g (n g) t X).toReal-(pantsEnergyCount H X t:ℝ)|
        ∂wpProbability G g (n g):=by
    filter_upwards [hI,hZI] with g hN hZ
    simpa only [integral_sub hN.1 hZ,Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ:=wpProbability G g (n g)) (f:=fun X:G.Moduli g (n g) (fun _=>0)=>
        (sourcePositiveCount W hGraph R g (n g) t X).toReal-(pantsEnergyCount H X t:ℝ))
  have hn0:=squeeze_zero' (Eventually.of_forall fun g=>abs_nonneg _) hb hL1
  have hz:Tendsto (fun g=>(∫X:G.Moduli g (n g) (fun _=>0),
      (sourcePositiveCount W hGraph R g (n g) t X).toReal ∂wpProbability G g (n g))-
      (∫X:G.Moduli g (n g) (fun _=>0),(pantsEnergyCount H X t:ℝ) ∂wpProbability G g (n g)))
      atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs] using hn0)
  simpa only [sub_add_cancel,zero_add] using hz.add hZM

end WP.V5.Stage1.SharpCountMatching
