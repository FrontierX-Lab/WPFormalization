import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Aggregate
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A real measurable WP bad event for the complete original nested path
classes. This is obtained from the actual MI first mean and Markov. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.NestedPlanarOrbits
open WP.External WP.RandomGeometry WP.V5.Stage1.NestedPlanar
open WP.V5.DenseGeometry MeasureTheory Set Filter
open scoped Classical ENNReal Topology
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    {g n:ℕ}

def nestedPathEvent (R delta:ℝ):Set (G.Moduli g n (fun _=>0)):=
  {X|1≤allNestedPathStatistic T R delta X}

lemma nested_path_event_measurable (MI:MirzakhaniIntegration G H T)(R delta:ℝ):
    MeasurableSet (nestedPathEvent T (g:=g) (n:=n) R delta):=
  measurableSet_le measurable_const (all_nested_path_statistic_measurable T MI R delta)

theorem actual_nested_path_event_probability_upper (MI:MirzakhaniIntegration G H T)
    (hg:3≤g)(hn:1≤n)(R delta:ℝ)(hR:0≤R)(hd:0≤delta):
    wpProbability G g n (nestedPathEvent T R delta)≤
      ENNReal.ofReal (Real.exp (2*delta)*nestedZeroBoundaryRectangleSum P g n R delta):=by
  have hm:=meas_ge_le_lintegral_div (μ:=wpProbability G g n)
    (all_nested_path_statistic_measurable T MI R delta).aemeasurable
    (by norm_num:(1:ℝ≥0∞)≠0) (by norm_num:(1:ℝ≥0∞)≠⊤)
  have hh:wpProbability G g n (nestedPathEvent T R delta)≤
      ∫⁻X,allNestedPathStatistic T R delta X ∂wpProbability G g n:=by
    simpa only [div_one,nestedPathEvent] using hm
  exact hh.trans (actual_all_nested_path_mean_upper T MI hg hn R delta hR hd)

/-- The actual complete nested-path event vanishes for growing R with
R*delta->0, in the source bounded-density regime. No random event/law is
assumed. Both same physical rectangles and all original cusp labels are kept. -/
theorem original_nested_path_probability_tendsto_zero (MI:MirzakhaniIntegration G H T)
    (M:ℝ)(hM:0<M)(nseq:ℕ→ℕ)
    (hn:Tendsto (fun g:ℕ=>(nseq g:ℝ)/Real.sqrt g) atTop atTop)
    (hden:∀ᶠg in atTop,(nseq g:ℝ)≤M*(g:ℝ))
    (R delta:ℕ→ℝ)(hR:∀ᶠg in atTop,0≤R g)(hd:∀ᶠg in atTop,0≤delta g)
    (hdlim:Tendsto delta atTop (𝓝 0))(hprod:Tendsto (fun g=>R g*delta g) atTop (𝓝 0)):
    (∀g,MeasurableSet (nestedPathEvent T (g:=g) (n:=nseq g) (R g) (delta g))) ∧
    Tendsto (fun g=>wpProbability G g (nseq g) (nestedPathEvent T (R g) (delta g))) atTop (𝓝 0):=by
  refine ⟨fun _=>nested_path_event_measurable T MI _ _,?_⟩
  have hh:=nested_rectangle_prefactor_tendsto_zero P M hM nseq hn hden R delta hR hd hdlim hprod
  have hu:Tendsto (fun g=>ENNReal.ofReal (Real.exp (2*delta g)*
      nestedZeroBoundaryRectangleSum P g (nseq g) (R g) (delta g))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _=>zero_le))
  have hninf:=pants_fast_cusps_tendsto_atTop nseq hn
  filter_upwards [eventually_ge_atTop (3:ℕ),hninf.eventually_ge_atTop 1,hR,hd] with g hg hng hRg hdg
  exact actual_nested_path_event_probability_upper T MI hg hng _ _ hRg hdg

/-- Literal Section 17 fourth/first cutoff event. Its actual WP probability
tends to zero; this is still the nested PATH class event, pending the remaining
pure graph recognition/root-leaf isolation implication. -/
theorem literal_nested_path_probability_tendsto_zero (MI:MirzakhaniIntegration G H T)
    (M:ℝ)(hM:0<M)(nseq:ℕ→ℕ)
    (hn:Tendsto (fun g:ℕ=>(nseq g:ℝ)/Real.sqrt g) atTop atTop)
    (hden:∀ᶠg in atTop,(nseq g:ℝ)≤M*(g:ℝ))(D:ℝ):
    Tendsto (fun g=>
      let Q:=primitivePlanarEffectiveScale g (nseq g)
      let delta:=(supercriticalCutoffs Q D).1
      let R:=(supercriticalCutoffs Q D).2.2.2.1
      wpProbability G g (nseq g) (nestedPathEvent T R delta)) atTop (𝓝 0):=by
  have hh:=literal_nested_rectangle_prefactor_tendsto_zero P M hM nseq hn hden D
  have hu:Tendsto (fun g=>
      let Q:=primitivePlanarEffectiveScale g (nseq g)
      let delta:=(supercriticalCutoffs Q D).1
      let R:=(supercriticalCutoffs Q D).2.2.2.1
      ENNReal.ofReal (Real.exp (2*delta)*nestedZeroBoundaryRectangleSum P g (nseq g) R delta)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _=>zero_le))
  have hninf:=pants_fast_cusps_tendsto_atTop nseq hn
  have hQ:=primitive_planar_scale_tendsto_atTop nseq hn
  filter_upwards [eventually_ge_atTop (3:ℕ),hninf.eventually_ge_atTop 1,hQ.eventually_gt_atTop 0] with g hg hng hQg
  exact actual_nested_path_event_probability_upper T MI hg hng _ _
    (Real.rpow_nonneg hQg.le _) (Real.rpow_nonneg hQg.le _)

end WP.V5.Stage1.NestedPlanarOrbits
