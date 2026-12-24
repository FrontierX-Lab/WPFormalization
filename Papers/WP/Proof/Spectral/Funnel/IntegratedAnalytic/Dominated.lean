import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Liouville
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.WaistProduct

/-! The small general calculus step needed for the paper's actual A(z).
No geometric estimate is assumed here; the actual consumer derives its
majorant from the proved primitive count and full waist tail. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology
namespace WP.V5.Spectral.IntegratedAnalytic
open MeasureTheory Set Filter Complex ModelZeta

lemma aestronglyMeasurable_param_deriv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℂ → α → ℂ) (z : ℂ)
    (hm : ∀ w, AEStronglyMeasurable (f w) μ)
    (hd : ∀ s, DifferentiableAt ℂ (fun w => f w s) z) :
    AEStronglyMeasurable (fun s => deriv (fun w => f w s) z) μ := by
  let t : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have ht : Tendsto t atTop (𝓝 (0 : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    exact h
  have htn : Tendsto t atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht, Eventually.of_forall ?_⟩
    intro n
    change t n ≠ 0
    dsimp [t]
    exact_mod_cast (one_div_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n s => (t n)⁻¹ • (f (z + t n) s - f z s))
    (fun n => ((hm (z + t n)).sub (hm z)).const_smul ((t n)⁻¹))
  exact Eventually.of_forall (fun s => (hd s).hasDerivAt.tendsto_slope_zero.comp htn)

lemma re_lower_of_dist_le {z w : ℂ} {r : ℝ} (h : dist z w ≤ r) : w.re - r ≤ z.re := by
  have hn := Complex.re_le_norm (w - z)
  rw [Complex.sub_re, ← dist_eq_norm, dist_comm w z] at hn
  linarith

/-- Local norm domination on each closed right half-plane suffices for a
true holomorphic integral. Cauchy's estimate supplies the derivative bound;
its measurability follows from actual difference quotients. -/
theorem analytic_integral_of_halfplane_majorant {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℂ → α → ℂ)
    (hm : ∀ z, AEStronglyMeasurable (f z) μ)
    (hd : ∀ s, AnalyticOnNhd ℂ (fun z => f z s) (rightHalfPlane 1))
    (hb : ∀ a : ℝ, 1 < a → ∃ H : α → ℝ, Integrable H μ ∧
      ∀ s z, a ≤ z.re → ‖f z s‖ ≤ H s) :
    AnalyticOnNhd ℂ (fun z => ∫ s, f z s ∂μ) (rightHalfPlane 1) := by
  have hdiff : DifferentiableOn ℂ (fun z => ∫ s, f z s ∂μ) (rightHalfPlane 1) := by
    intro z hz
    let a := (1 + z.re) / 2
    have ha : 1 < a := by dsimp [a]; change 1 < z.re at hz; linarith
    let r := (z.re - a) / 4
    have hr : 0 < r := by dsimp [r, a]; change 1 < z.re at hz; linarith
    obtain ⟨H, hH, hbound⟩ := hb a ha
    have hball (w : ℂ) (hw : w ∈ Metric.ball z r) : a < w.re := by
      have he := re_lower_of_dist_le (le_of_lt (Metric.mem_ball.mp hw))
      dsimp [r] at he
      dsimp [a] at he ⊢
      change 1 < z.re at hz
      linarith
    have hclosure (w : ℂ) (hw : w ∈ Metric.ball z r) :
        Metric.closedBall w r ⊆ rightHalfPlane a := by
      intro v hv
      have he1 := re_lower_of_dist_le (le_of_lt (Metric.mem_ball.mp hw))
      have he2 := re_lower_of_dist_le (Metric.mem_closedBall.mp hv)
      change a < v.re
      dsimp [r] at he1 he2
      change 1 < z.re at hz
      dsimp [a] at he1 he2 ⊢
      linarith
    have hderivbound (s : α) (w : ℂ) (hw : w ∈ Metric.ball z r) :
        ‖deriv (fun q => f q s) w‖ ≤ H s / r := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      · apply ((hd s).differentiableOn.mono (fun v hv => ?_)).diffContOnCl_ball (Subset.refl _)
        exact lt_trans ha (hclosure w hw hv)
      · intro v hv
        have hvb : v ∈ Metric.closedBall w r := Metric.sphere_subset_closedBall hv
        exact hbound s v (hclosure w hw hvb).le
    have hpoint (s : α) (w : ℂ) (hw : w ∈ Metric.ball z r) :
        HasDerivAt (fun q => f q s) (deriv (fun q => f q s) w) w :=
      ((hd s w (ha.trans (hball w hw))).differentiableAt).hasDerivAt
    have hmeas := aestronglyMeasurable_param_deriv μ f z hm
      (fun s => (hd s z hz).differentiableAt)
    have hint : Integrable (f z) μ := hH.mono' (hm z) (Eventually.of_forall
      (fun s => hbound s z (by dsimp [a]; change 1 < z.re at hz; linarith)))
    have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := f) (F' := fun w s => deriv (fun q => f q s) w)
      (bound := fun s => H s / r) (Metric.ball_mem_nhds z hr)
      (Eventually.of_forall hm) hint hmeas
      (Eventually.of_forall hderivbound) (hH.div_const r) (Eventually.of_forall hpoint)
    exact hh.2.differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd (rightHalfPlane_isOpen 1)

end WP.V5.Spectral.IntegratedAnalytic
