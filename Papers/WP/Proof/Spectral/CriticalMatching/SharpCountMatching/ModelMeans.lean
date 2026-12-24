import Papers.WP.Proof.Critical.PantsUI.EnergyMean
import Papers.WP.Proof.Critical.EnergyIncrement.PrefixContinuity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.SharpCountMatching
open Set Filter MeasureTheory WP.External WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.PantsEnergy
open scoped ENNReal _root_.Topology

lemma real_nat_integral_eq_lintegral_toReal {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)(Z:Ω→ℕ)(hZ:Measurable Z) :
    (∫X,(Z X:ℝ) ∂μ)=(∫⁻X,(Z X:ENNReal) ∂μ).toReal := by
  have hm:Measurable (fun X=>(Z X:ENNReal)):=
    (measurable_of_countable (fun k:ℕ=>(k:ENNReal))).comp hZ
  simpa only [ENNReal.toReal_natCast] using integral_toReal hm.aemeasurable
    (Eventually.of_forall fun X=>ENNReal.natCast_lt_top (Z X))

lemma real_nat_integrable_of_lintegral_finite {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)(Z:Ω→ℕ)(hZ:Measurable Z)(hfinite:(∫⁻X,(Z X:ENNReal) ∂μ)<⊤) :
    Integrable (fun X=>(Z X:ℝ)) μ := by
  have hm:Measurable (fun X=>(Z X:ENNReal)):=
    (measurable_of_countable (fun k:ℕ=>(k:ENNReal))).comp hZ
  simpa only [ENNReal.toReal_natCast] using
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfinite.ne

/-- The true original model mean has an eventually integrable real form.
The finite ENN limit, not the convention infinity.toReal=0, supplies this. -/
theorem literal_model_real_mean_tendsto {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    (MI:MirzakhaniIntegration G H T)(hE:ModelEnergyRange)(c:ℝ)(hc:0 ≤ c)
    (n:ℕ→ℕ)(hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (t:ℝ)(ht:t<1/4) :
    (∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>(pantsEnergyCount H X t:ℝ))
      (wpProbability G g (n g))) ∧
    Tendsto (fun g=>∫X:G.Moduli g (n g) (fun _=>0),(pantsEnergyCount H X t:ℝ)
      ∂wpProbability G g (n g)) atTop
      (𝓝 ((energyIntensity c hE {e:ActualOperator.LowEnergy | e.val ≤ t}).toReal)) := by
  have h:=PantsUI.literal_energy_count_mean_tendsto T MI hE c hc n hn t ht
  have hf:=EnergyIncrement.energy_prefix_finite c hE t ht
  have hm(g:ℕ):Measurable (fun X:G.Moduli g (n g) (fun _=>0)=>pantsEnergyCount H X t):=
    pantsEnergyCount_measurable_below_quarter H t ht
  refine ⟨?_,?_⟩
  · filter_upwards [h.eventually (isOpen_Iio.mem_nhds hf)] with g hg
    exact real_nat_integrable_of_lintegral_finite _ _ (hm g) hg
  · have hr:=(ENNReal.tendsto_toReal hf.ne).comp h
    apply hr.congr'
    exact Eventually.of_forall fun g=>(real_nat_integral_eq_lintegral_toReal _ _ (hm g)).symm

end WP.V5.Stage1.SharpCountMatching
