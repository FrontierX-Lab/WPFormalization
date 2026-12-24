import Papers.WP.Proof.Analysis.Painleve.Borel.SlitBorelContinuation
import Papers.WP.Proof.Analysis.Painleve.Borel.BorelLocalGeometry
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.PathConnected

/-! Complex conjugation of the actual native Borel continuation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveBorel

open Complex Filter Metric Set
open WP.External.PainleveAnalytic
open scoped Topology ComplexConjugate

theorem hasDerivAt_conj_reflection {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (conj z)) : HasDerivAt (fun w => conj (f (conj w))) (conj f') z := by
  have hm : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    intro he
    apply hw
    have hEq : conj w = conj z := Set.mem_singleton_iff.mp he
    have hEq' := congrArg (conj : ℂ → ℂ) hEq
    exact Set.mem_singleton_iff.mpr (by simpa only [conj_conj] using hEq')
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h := Complex.continuous_conj.continuousAt.tendsto.comp (hf.tendsto_slope.comp hm)
  apply h.congr
  intro w
  simp only [Function.comp_apply, slope_fun_def_field, map_div₀, map_sub, conj_conj]

private theorem borelSlit_conj_mem {z : ℂ} (hz : z ∈ borelSlit) : conj z ∈ borelSlit := by
  change (conj z).im ≠ 0 ∨ |(conj z).re| < 1
  change z.im ≠ 0 ∨ |z.re| < 1 at hz
  simpa only [Complex.conj_im, Complex.conj_re, neg_ne_zero] using hz

private theorem nativeGerm_conj (z : ℂ) : H (conj z) = conj (H z) := calc
  _ = ∑' n : ℕ, (coefficient n : ℂ) * (conj z) ^ n := H_eq_tsum _
  _ = ∑' n : ℕ, conj ((coefficient n : ℂ) * z ^ n) := by
    apply tsum_congr
    intro n
    rw [map_mul, map_pow, map_ratCast]
  _ = _ := by
    rw [H_eq_tsum]
    exact (RCLike.conjCLE.map_tsum (f := fun n : ℕ => (coefficient n : ℂ) * z ^ n)).symm

/-- The original Borel continuation takes conjugate values on conjugate slit points. -/
theorem slitBorelH_conj {z : ℂ} (hz : z ∈ borelSlit) : slitBorelH (conj z) = conj (slitBorelH z) := by
  let g (w : ℂ) := conj (slitBorelH (conj w))
  have hg : AnalyticOnNhd ℂ g borelSlit := by
    apply DifferentiableOn.analyticOnNhd _ borelSlit_open
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    exact (hasDerivAt_conj_reflection
      ((slitBorelH_analytic _ (borelSlit_conj_mem hw)).differentiableAt.hasDerivAt)).differentiableAt
  have h0 : (0 : ℂ) ∈ borelSlit := Or.inr (by norm_num)
  have hEq : g =ᶠ[𝓝 (0 : ℂ)] slitBorelH := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with w hw
    have hw' : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    have hc : ‖conj w‖ < 1 := by simpa only [norm_conj] using hw'
    dsimp only [g]
    rw [slitBorelH_eq_H hc, nativeGerm_conj, conj_conj, slitBorelH_eq_H hw']
  have he := hg.eqOn_of_preconnected_of_eventuallyEq slitBorelH_analytic
    (borelSlit_starConvex_zero.isPathConnected h0).isConnected.isPreconnected h0 hEq hz
  simpa only [g, conj_conj] using congrArg (conj : ℂ → ℂ) he

end WP.Analysis.PainleveBorel
