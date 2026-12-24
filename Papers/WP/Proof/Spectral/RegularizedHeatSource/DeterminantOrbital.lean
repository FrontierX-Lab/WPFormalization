import Papers.WP.Proof.Spectral.RegularizedHeatSource.HeatDensityContinuity
import Papers.WP.Proof.Spectral.RegularizedHeatSource.LimitHeatAnalytic

/-! The canonical orbital heat integrals in (19.15) and Appendix V.5. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- The area term removed from the canonical heat limit (19.12).
The real value is the uncut orbital heat on the positive time axis. -/
def wpOrbitalHeatLimit (M : HuangBorderedModuliFamily.{u,v,w} G) (θ t : ℝ) : ℝ :=
  (wpRegularizedHeatLimit M θ (t:ℂ) -
    ((2*Real.pi*(1+2*θ):ℝ):ℂ)*hyperbolicPlaneHeatDensity (t:ℂ)).re

/-- The original limiting orbital integral of (19.15). -/
def wpOrbitalHeatLimitIntegral
    (M : HuangBorderedModuliFamily.{u,v,w} G) (θ : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), wpOrbitalHeatLimit M θ t / t

variable (W : ClassicalWPSource SB)

/-- The original single-surface orbital integral of Appendix V.5. -/
def actualWpOrbitalHeatIntegral {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  (∫ t in Ioo (0:ℝ) 1, (actualWpFullHeatOrbital W X (t:ℂ)).re / t) +
    ∫ t in Ioi (1:ℝ), ((actualWpFullHeatOrbital W X (t:ℂ)).re-1) / t

variable (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
  (AC : AmbientCurveCompatibility A T)
  (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource S M)

include N MI AC in
/-- At every original positive heat time the uncut orbital term has the
real limit used in the determinant, with its actual WP L¹ normalization. -/
theorem actual_wp_real_orbital_heat_limit_L1
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0 < t) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      (actualWpFullHeatOrbital W X (t:ℂ)).re / (ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |(actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ) - wpOrbitalHeatLimit M θ t|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  have htC : 0 < (t:ℂ).re := by simpa only [Complex.ofReal_re] using ht
  obtain ⟨L,hCut,hInt,hLimit⟩ :=
    actual_wp_full_heat_orbital_L1 W T MI AC S M N gs ns hn θ hθ hRate (t:ℂ) htC
  have hChoose : ∃ L : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue M θ R (t:ℂ)) atTop (𝓝 L) := ⟨L,hCut⟩
  have hL : wpOrbitalHeatLimit M θ t = L.re := by
    rw [wpOrbitalHeatLimit, wpRegularizedHeatLimit, dite_eq_left hChoose,
      tendsto_nhds_unique hChoose.choose_spec hCut, add_sub_cancel_left]
  refine ⟨?_,?_⟩
  · filter_upwards [hInt] with i hi
    have hRi : Integrable (fun X => (actualWpFullHeatOrbital W X (t:ℂ)/(ns i:ℂ)).re)
        (wpProbability G (gs i) (ns i)) := hi.re
    simpa only [←Complex.ofReal_natCast,Complex.div_ofReal_re] using hRi
  rw [hL]
  apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) ?_ hLimit
  filter_upwards [hInt,hn.eventually_ge_atTop 3] with i hi hni
  let μ := wpProbability G (gs i) (ns i)
  let : IsProbabilityMeasure μ := positive_cusps_probability G (gs i) (ns i)
    (by unfold WP.Stable; omega) (by omega)
  let f (X : G.Moduli (gs i) (ns i) (fun _ => 0)) :=
    actualWpFullHeatOrbital W X (t:ℂ)/(ns i:ℂ)-L
  have hI : Integrable f μ := hi.sub (integrable_const L)
  have hRi : Integrable (fun X => (f X).re) μ := hI.re
  have hR := integral_mono hRi.abs hI.norm (fun X => Complex.abs_re_le_norm (f X))
  simpa only [f,μ,Complex.sub_re,←Complex.ofReal_natCast,Complex.div_ofReal_re] using hR

include N MI AC in
/-- The same uncut orbital limit is continuous in density at fixed time,
including the actual zero-density endpoint. -/
theorem wp_orbital_heat_limit_density_continuousOn (t : ℝ) (ht : 0 < t) :
    ContinuousOn (fun θ => wpOrbitalHeatLimit M θ t) (Ici (0:ℝ)) := by
  have hCont := wp_regularized_heat_density_continuousOn W S M N T MI AC (t:ℂ)
    (by simpa only [Complex.ofReal_re] using ht)
  unfold wpOrbitalHeatLimit
  exact Complex.continuous_re.comp_continuousOn
    (hCont.sub ((show Continuous (fun θ : ℝ =>
      ((2*Real.pi*(1+2*θ):ℝ):ℂ)*hyperbolicPlaneHeatDensity (t:ℂ)) by fun_prop)).continuousOn)

/-- The fixed hyperbolic-plane heat density is continuous in positive real time. -/
theorem plane_heat_continuousOn_pos :
    ContinuousOn (fun t : ℝ => hyperbolicPlaneHeatDensity (t:ℂ)) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  let F (s r : ℝ) :=
    Complex.exp (-(s:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*(r:ℂ)*Complex.tanh (Real.pi*r)
  let c := t/2
  have hc : 0 < c := half_pos ht'
  have hNear : ∀ᶠ s : ℝ in 𝓝 t, c < s := Ioi_mem_nhds (half_lt_self ht')
  let h (r : ℝ) := Real.exp (-c/4)*‖(r:ℂ)*Complex.exp (-(c:ℂ)*(r:ℂ)^2)‖
  have hi : Integrable h := by
    exact (integrable_mul_cexp_neg_mul_sq (show 0 < (c:ℂ).re by
      simpa only [Complex.ofReal_re] using hc)).norm.const_mul _
  have hI : ContinuousAt (fun s : ℝ => ∫ r, F s r) t := by
    apply continuousAt_of_dominated (bound := h)
    · filter_upwards [hNear] with s hs
      exact (plane_heat_integrand_integrable (s:ℂ)
        (by rw [Complex.ofReal_re]; exact hc.trans hs)).aestronglyMeasurable
    · filter_upwards [hNear] with s hs
      exact ae_of_all _ (fun r => plane_heat_integrand_norm_bound c hc (s:ℂ)
        (by rw [Complex.ofReal_re]; exact hs.le) r)
    · exact hi
    · apply ae_of_all
      intro r
      exact (show Continuous (fun s : ℝ => F s r) by dsimp only [F]; fun_prop).continuousAt
  exact (continuousAt_const.mul hI).continuousWithinAt

include N MI AC in
/-- The real limiting orbital integrand is continuous at every positive time. -/
theorem wp_orbital_heat_limit_time_continuousOn
    (hGraph : SourceGraphCertificates W) (E : SourceEisensteinFamily W hGraph)
    (hE : SourceEisensteinIdentification W hGraph E) (θ : ℝ) (hθ : 0 ≤ θ) :
    ContinuousOn (wpOrbitalHeatLimit M θ) (Ioi 0) := by
  obtain ⟨gs,ns,hn,hRate⟩ := exists_cusp_genus_ratio_sequence θ hθ
  have hMain := wp_regularized_heat_limit_analyticOnNhd W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate
  have hMap : MapsTo ((↑) : ℝ → ℂ) (Ioi 0) {z : ℂ | 0 < z.re} := by
    intro t ht
    change 0 < (t:ℂ).re
    rw [Complex.ofReal_re]
    exact ht
  have hAt := hMain.continuousOn.comp Complex.continuous_ofReal.continuousOn hMap
  unfold wpOrbitalHeatLimit
  exact Complex.continuous_re.comp_continuousOn
    (hAt.sub (continuousOn_const.mul plane_heat_continuousOn_pos))

include N MI AC in
/-- The mean of the true WP orbital heat has the same real limit. -/
theorem actual_wp_real_orbital_heat_mean_tendsto
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      (actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ)
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 (wpOrbitalHeatLimit M θ t)) := by
  obtain ⟨hI,hL⟩ := actual_wp_real_orbital_heat_limit_L1 W T MI AC S M N gs ns hn θ hθ hRate t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hI,hL.eventually_lt_const hε,hn.eventually_ge_atTop 3] with i hi hLt hNi
  let μ := wpProbability G (gs i) (ns i)
  let : IsProbabilityMeasure μ := positive_cusps_probability G (gs i) (ns i)
    (by unfold WP.Stable; omega) (by omega)
  let Y (X : G.Moduli (gs i) (ns i) (fun _=>0)) := (actualWpFullHeatOrbital W X (t:ℂ)).re/(ns i:ℝ)
  let v := wpOrbitalHeatLimit M θ t
  have hYi : Integrable Y μ := hi
  have hId : (∫ X, Y X ∂μ) - v = ∫ X, Y X - v ∂μ := by
    rw [integral_sub hYi (integrable_const v), integral_const]
    simp
  change dist (∫ X, Y X ∂μ) v < ε
  rw [Real.dist_eq,hId]
  exact (abs_integral_le_integral_abs (f := fun X => Y X-v)).trans_lt hLt

end WP.V5.Stage1.RegularizedHeat
