import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceCompactTimeL1
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The deterministic heat limit is holomorphic. On each compact disk the
WP expected supremum selects actual analytic sample functions converging
uniformly. Borel regularity of derivative evaluations uses difference quotients. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)

/-- The original uncut deterministic limiting function is holomorphic on
the full right half-plane. -/
theorem wp_regularized_heat_limit_analyticOnNhd
    (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ)) :
    AnalyticOnNhd ℂ (wpRegularizedHeatLimit M θ) {z : ℂ | 0 < z.re} := by
  intro z hz
  let r := z.re/2
  have hr : 0 < r := half_pos hz
  let K := Metric.closedBall z r
  have hK : IsCompact K := isCompact_closedBall z r
  have hchoose : 2*r ≤ z.re := by dsimp [r]; linarith
  have hKr (w : ℂ) (hw : w ∈ K) : 0 < w.re := hr.trans_le (closedBall_rightHalfplane r hchoose hw)
  obtain ⟨-,hI,hL⟩ := actual_wp_regularized_heat_compact_L1 W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate
    K hK hKr
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let F (i : ℕ) (X : Ω i) (w : ℂ) := actualWpRegularizedHeat W hGraph E hE X w/(ns i:ℂ)
  let L := wpRegularizedHeatLimit M θ
  let Q (i : ℕ) (X : Ω i) := sSup ((fun w => dist (F i X w) (L w)) '' K)
  have hsample (ε : ℝ) (hε : 0 < ε) : ∃ i : ℕ, ∃ X : Ω i, Q i X < ε := by
    have h : ∀ᶠ i in atTop, 3 ≤ ns i ∧ Integrable (Q i) (p i) ∧ (∫ X, Q i X ∂p i) < ε := by
      filter_upwards [hn.eventually_ge_atTop 3,hI,hL.eventually_lt_const hε] with i hi hiI hiL
      exact ⟨hi,hiI,hiL⟩
    obtain ⟨i,hni,hi,hlt⟩ := h.exists
    let _ : IsProbabilityMeasure (p i) := positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
    refine ⟨i,?_⟩
    by_contra! hnone
    have hh := integral_mono (integrable_const ε) hi hnone
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    exact hlt.not_ge hh
  let e (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  choose ii XX hXX using fun k : ℕ => hsample (e k) (he k)
  let Y (k : ℕ) := F (ii k) (XX k)
  have hAN (k : ℕ) : AnalyticOnNhd ℂ (Y k) {z : ℂ | 0 < z.re} := by
    simp only [Y,F,div_eq_mul_inv]
    exact (actual_wp_regularized_heat_analyticOnNhd W hGraph E hE (XX k)).mul analyticOnNhd_const
  have hUU : TendstoUniformlyOn Y L atTop K := by
    have hT : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hT.eventually_lt_const hε] with k hk w hw
    have hC : ContinuousOn (fun w => dist (Y k w) (L w)) K := by
      have hL' := (actual_wp_regularized_heat_compact_L1 W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate
        K hK hKr).1
      simp only [dist_eq_norm]
      exact (((hAN k).continuousOn.mono hKr).sub hL').norm
    have hBB : BddAbove ((fun w => dist (Y k w) (L w)) '' K) := (hK.image_of_continuousOn hC).bddAbove
    have hle := le_csSup hBB (mem_image_of_mem (fun w => dist (Y k w) (L w)) hw)
    have hli : dist (Y k w) (L w) < ε := hle.trans_lt ((hXX k).trans hk)
    simpa only [dist_comm] using hli
  have hU : Metric.ball z r ⊆ K := Metric.ball_subset_closedBall
  have hLAnal := ((hUU.mono hU).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun k => (hAN k).differentiableOn.mono (hU.trans hKr)))
    Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball
  exact hLAnal z (Metric.mem_ball_self hr)

/-- Fixed-time evaluations of every derivative are Borel if the original
complex observations are Borel at every point of the half-plane. -/
theorem heat_iteratedDeriv_measurable {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → ℂ → ℂ) (hA : ∀ X, AnalyticOnNhd ℂ (F X) {z : ℂ | 0 < z.re})
    (hM : ∀ z : ℂ, 0 < z.re → Measurable (fun X => F X z))
    (q : ℕ) (z : ℂ) (hz : 0 < z.re) : Measurable (fun X => iteratedDeriv q (F X) z) := by
  induction q generalizing z with
  | zero => simpa only [iteratedDeriv_zero] using hM z hz
  | succ q ih =>
    let d (k : ℕ) : ℂ := 1 / ((k:ℂ)+1)
    have hd0 (k : ℕ) : (0:ℝ) < (d k).re := by
      dsimp [d]
      rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_div,Complex.ofReal_re]
      positivity
    have hz' (k : ℕ) : 0 < (z+d k).re := by rw [Complex.add_re]; exact add_pos hz (hd0 k)
    have hdt : Tendsto d atTop (𝓝[≠] (0:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall (fun k => ?_)⟩
      simp only [mem_compl_iff,mem_singleton_iff]
      intro he
      have hh := hd0 k
      rw [he,Complex.zero_re] at hh
      exact (lt_irrefl 0) hh
    simp_rw [iteratedDeriv_succ]
    refine measurable_of_tendsto_metrizable
      (f:=fun k X => (d k)⁻¹ • (iteratedDeriv q (F X) (z+d k)-iteratedDeriv q (F X) z))
      (fun k => by
        change Measurable (fun X => (d k)⁻¹ * (iteratedDeriv q (F X) (z+d k)-iteratedDeriv q (F X) z))
        exact measurable_const.mul ((ih (z+d k) (hz' k)).sub (ih z hz))) ?_
    apply tendsto_pi_nhds.mpr
    intro X
    have hAq : AnalyticAt ℂ (iteratedDeriv q (F X)) z := by
      rw [iteratedDeriv_eq_iterate]
      exact AnalyticAt.iterated_deriv (hA X z hz) q
    have hD := hAq.differentiableAt.hasDerivAt
    exact hD.tendsto_slope_zero.comp hdt

end WP.V5.Stage1.RegularizedHeat
