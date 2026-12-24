import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.IntensityCDF
import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.ModelMeans
import Papers.WP.Proof.Spectral.CriticalMatching.HuangPrefixCDF.SourceCDF
import Papers.WP.Proof.Spectral.CriticalMatching.ActualMeanLower.SourceLower
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps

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

/-- Genuine coupled actual-prefix L1 matching from the exact actual eta
identity. The final source-facing result must call the independent true eta
producer: this hypothesis is not an external input license or new field.
Actual upper means, model means/UI, one-sided deficit and noncompactness are
all supplied by existing SAME-source proved producers in this proof. -/
theorem actual_prefix_L1_matching_of_actual_eta_identity {P:WP.PsiTheory}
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
    (∀ᶠg in atTop,
      Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
        (sourcePositiveCount W hGraph R g (n g) t X).toReal) (wpProbability G g (n g)) ∧
      Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
        |(sourcePositiveCount W hGraph R g (n g) t X).toReal-(pantsEnergyCount H X t:ℝ)|)
        (wpProbability G g (n g))) ∧
    Tendsto (fun g=>∫X:G.Moduli g (n g) (fun _=>0),
      |(sourcePositiveCount W hGraph R g (n g) t X).toReal-(pantsEnergyCount H X t:ℝ)|
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  have hUpper:=actual_huang_prefix_cdf_upper G H A B W D hGraph S RH R b V n c hc hn t ht0 ht4
  have hDict:=actual_eta_closed_prefix_dictionary V hEta c hE t ht4
  rw [hDict] at hUpper
  obtain ⟨hZI,hZM⟩:=literal_model_real_mean_tendsto T MI hE c hc.le n hn t ht4
  have hnc:=ActualSourceNoncompact.critical_actual_source_eventually_noncompact W n c hc hn
  obtain ⟨_hDI,hDM⟩:=ActualMeanLower.actual_real_deficit_integrable_and_mean_tendsto_zero
    D.slices F T AC Cuts MI hGraph R n c hc hn hnc t ht0 ht4
  refine ⟨?_,?_⟩
  · filter_upwards [hUpper 1 zero_lt_one,hZI] with g hN hZ
    exact ⟨hN.1,by simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hN.1.sub hZ).norm⟩
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun g=>ha.trans_le (integral_nonneg fun X=>abs_nonneg _)
    · intro ε hε
      let δ:ℝ:=ε/5
      have hδ:0 < δ:=by dsimp [δ];positivity
      filter_upwards [hUpper δ hδ,hZI,
        hZM.eventually (isOpen_Ioi.mem_nhds (sub_lt_self _ hδ)),
        hDM.eventually (isOpen_Iio.mem_nhds hδ)]
        with g hN hZ hlow hdef
      rw [ActualMeanLower.actual_count_signed_L1_identity W hGraph R g (n g) t hN.1 hZ]
      dsimp [δ] at hN hlow hdef ⊢
      linarith

end WP.V5.Stage1.SharpCountMatching
