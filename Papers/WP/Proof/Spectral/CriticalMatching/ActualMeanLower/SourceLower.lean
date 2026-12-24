import Papers.WP.Proof.Spectral.CriticalMatching.ActualMeanLower.MeanBudget
import Papers.WP.Proof.Spectral.CriticalMatching.OneSidedDeficit.SourceLimit
import Papers.WP.Proof.Critical.PantsUI.EnergyMean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT
namespace WP.V5.Stage1.ActualMeanLower
open Set MeasureTheory Filter WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal _root_.Topology
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc₀:CompleteAmbient A}
  {B₀:SourceBundle A hc₀}{W₀:ClassicalWPSource B₀}


/-- Genuine actual expected-prefix lower limit, internally supplied by physical model means and the proved actual one-sided deficit. No upper mean/intensity equality/law premise is added. -/
theorem actual_expected_prefix_liminf_lower
    (D₀:ClassicalBorderedSlices W₀)(F₀:ActualFunnelFamily)
    (T:MulticurveTopology.{u,v,w,uT} G H)(AC:AmbientCurveCompatibility A T)
    (Cuts:ActualCutRealizationData A T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hGraph:SourceGraphCertificates W₀)(R:SpectralClassicalRegularity W₀ hGraph)
    (n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (hnc:∀ᶠg in atTop,∀(hs:WP.Stable g (n g))(X:G.Moduli g (n g) (fun _=>0)),
      ¬IsCompact (univ:Set (ActualPDE.Surface (sourceLift W₀ g (n g) hs X).group)))
    (hE:ModelEnergyRange)(t:ℝ)(ht0:0 < t)(ht4:t < 1/4) :
    energyIntensity c hE {e:ActualOperator.LowEnergy | e.val≤t} ≤
      atTop.liminf (fun g=>∫⁻X:G.Moduli g (n g) (fun _=>0),
        sourcePositiveCount W₀ hGraph R g (n g) t X ∂wpProbability G g (n g)) := by
  have hm:=PantsUI.literal_energy_count_mean_tendsto T MI hE c hc.le n hn t ht4
  have hd:=actual_one_sided_deficit_tendsto_zero D₀ F₀ T AC Cuts MI hGraph R n c hc hn hnc t ht0 ht4
  calc
    _ = atTop.liminf (fun g=>∫⁻X:G.Moduli g (n g) (fun _=>0),
        (pantsEnergyCount H X t:ENNReal) ∂wpProbability G g (n g)):=hm.liminf_eq.symm
    _ ≤ atTop.liminf (fun g=>(∫⁻X:G.Moduli g (n g) (fun _=>0),
        sourcePositiveCount W₀ hGraph R g (n g) t X ∂wpProbability G g (n g))+
        ∫⁻X:G.Moduli g (n g) (fun _=>0),sourceCountDeficit W₀ hGraph R g (n g) t X
          ∂wpProbability G g (n g)):=
      liminf_le_liminf (Eventually.of_forall fun g=>model_mean_le_actual_mean_add_deficit W₀ hGraph R g (n g) t)
    _ = _:=ENNReal.liminf_add_of_right_tendsto_zero hd _

/-- The SAME positive deficit has a genuine eventually integrable real expectation tending to zero; this is not an infinity-toReal convention. -/
theorem actual_real_deficit_integrable_and_mean_tendsto_zero
    (D₀:ClassicalBorderedSlices W₀)(F₀:ActualFunnelFamily)
    (T:MulticurveTopology.{u,v,w,uT} G H)(AC:AmbientCurveCompatibility A T)
    (Cuts:ActualCutRealizationData A T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hGraph:SourceGraphCertificates W₀)(R:SpectralClassicalRegularity W₀ hGraph)
    (n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (hnc:∀ᶠg in atTop,∀(hs:WP.Stable g (n g))(X:G.Moduli g (n g) (fun _=>0)),
      ¬IsCompact (univ:Set (ActualPDE.Surface (sourceLift W₀ g (n g) hs X).group)))
    (t:ℝ)(ht0:0 < t)(ht4:t < 1/4) :
    (∀ᶠg in atTop, Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourceCountDeficit W₀ hGraph R g (n g) t X).toReal) (wpProbability G g (n g))) ∧
    Tendsto (fun g=>∫X:G.Moduli g (n g) (fun _=>0),
      (sourceCountDeficit W₀ hGraph R g (n g) t X).toReal ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  have hd:=actual_one_sided_deficit_tendsto_zero D₀ F₀ T AC Cuts MI hGraph R n c hc hn hnc t ht0 ht4
  have hfinite(g:ℕ)(X:G.Moduli g (n g) (fun _=>0)) :
      sourceCountDeficit W₀ hGraph R g (n g) t X < ⊤ :=
    (sourceCountDeficit_le_count W₀ hGraph R g (n g) t X).trans_lt (ENNReal.natCast_lt_top _)
  refine ⟨?_,?_⟩
  · filter_upwards [ENNReal.tendsto_nhds_zero.1 hd 1 zero_lt_one] with g hg
    exact integrable_toReal_of_lintegral_ne_top
      (sourceCountDeficit_measurable W₀ hGraph R g (n g) t ht0 ht4).aemeasurable
      ((hg.trans_lt ENNReal.one_lt_top).ne)
  · have hreal:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd
    rw [ENNReal.toReal_zero] at hreal
    have heq(g:ℕ) :
        (∫X:G.Moduli g (n g) (fun _=>0),(sourceCountDeficit W₀ hGraph R g (n g) t X).toReal
          ∂wpProbability G g (n g)) =
        (∫⁻X:G.Moduli g (n g) (fun _=>0),sourceCountDeficit W₀ hGraph R g (n g) t X
          ∂wpProbability G g (n g)).toReal :=
      integral_toReal (sourceCountDeficit_measurable W₀ hGraph R g (n g) t ht0 ht4).aemeasurable
        (Eventually.of_forall (hfinite g))
    exact hreal.congr' (Eventually.of_forall fun g=>(heq g).symm)

end WP.V5.Stage1.ActualMeanLower
