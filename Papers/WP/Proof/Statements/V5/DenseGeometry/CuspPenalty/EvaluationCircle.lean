import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationSeries

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WP.V5.DenseGeometry.EvaluationBridge
open Set MeasureTheory

lemma numerator_analytic (P : PsiTheory) (h l v w : ℕ) (p genera : Fin w → ℕ) (theta : ℝ) :
    AnalyticOnNhd ℂ (allocationNumerator P h l v w p genera theta) (Metric.ball 0 xCritical) := by
  intro z hz
  unfold allocationNumerator
  apply AnalyticAt.mul
  · apply AnalyticAt.mul
    · apply AnalyticAt.mul
      · apply Finset.analyticAt_fun_sum
        intro a _ha
        exact analyticAt_const.mul (analyticAt_id.pow a)
      · exact (marked_generating_analytic_disk P 0 1 z hz).pow l
    · exact (marked_generating_analytic_disk P 0 2 z hz).pow v
  · apply Finset.analyticAt_fun_prod
    intro i _hi
    exact marked_generating_analytic_disk P (genera i) (p i) z hz

/-- Same actual numerator, bounded by its original positive real factors. -/
theorem numerator_norm_le (P : PsiTheory) (h l v w : ℕ) (p genera : Fin w → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hr : 1 ≤ l+2*v+∑ i,p i) (theta x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) (z : ℂ) (hz : ‖z‖ ≤ x) :
    ‖allocationNumerator P h l v w p genera theta z‖ ≤
      truncatedMarkedF P h (l+2*v+∑i,p i) theta x *
        markedF P 0 1 x^l * markedF P 0 2 x^v * ∏i,markedF P (genera i) (p i) x := by
  have ht := truncated_norm_le P h _ hr theta x hx.1 z hz
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (marked_norm_le P 0 1 (by omega) x hx z hz) l
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (marked_norm_le P 0 2 (by omega) x hx z hz) v
  have hprod : (∏i,‖iteratedDeriv (p i) (Phi P (genera i)) z‖) ≤
      ∏i,markedF P (genera i) (p i) x := by
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      (fun i _ => marked_norm_le P (genera i) (p i) (hp i) x hx z hz)
  have ht0 := (norm_nonneg _).trans ht
  have h10 := (pow_nonneg (norm_nonneg _) l).trans h1
  have h20 := (pow_nonneg (norm_nonneg _) v).trans h2
  unfold allocationNumerator
  dsimp only
  rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,norm_prod]
  exact mul_le_mul (mul_le_mul (mul_le_mul ht h1 (by positivity) ht0)
    h2 (by positivity) (mul_nonneg ht0 h10)) hprod (by positivity)
    (mul_nonneg (mul_nonneg ht0 h10) h20)

/-- The actual Cauchy coefficient bound. It is an inequality about the
literal Phi numerator, without a geometric orbit interpretation. -/
theorem numerator_coefficient_bound (P : PsiTheory) (h l v w : ℕ) (p genera : Fin w → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hr : 1 ≤ l+2*v+∑ i,p i) (theta x : ℝ)
    (hx : x ∈ Ioo (0 : ℝ) xCritical) (n : ℕ) :
    realCoeff (allocationNumerator P h l v w p genera theta) n * x^n ≤
      truncatedMarkedF P h (l+2*v+∑i,p i) theta x *
        markedF P 0 1 x^l * markedF P 0 2 x^v * ∏i,markedF P (genera i) (p i) x := by
  let F := allocationNumerator P h l v w p genera theta
  let B := truncatedMarkedF P h (l+2*v+∑i,p i) theta x *
    markedF P 0 1 x^l * markedF P 0 2 x^v * ∏i,markedF P (genera i) (p i) x
  have ha := numerator_analytic P h l v w p genera theta
  have hn (t : ℝ) : ‖(x : ℂ)*Complex.exp ((t : ℂ)*Complex.I)‖ = x := by
    rw [norm_mul,Complex.norm_of_nonneg hx.1.le,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hc : Continuous (fun t : ℝ => F ((x : ℂ)*Complex.exp ((t : ℂ)*Complex.I))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (ha _ (by simpa only [Metric.mem_ball,dist_zero_right,hn t] using hx.2)).continuousAt.comp
      (by fun_prop)
  have hi := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
    (hc.norm.intervalIntegrable _ _) intervalIntegrable_const
    (fun t _ => numerator_norm_le P h l v w p genera hp hr theta x ⟨hx.1.le,hx.2⟩ _ (hn t).le)
  have hb := PositiveConvolution.realCoeff_circle_integral_bound F xCritical x hx.1 hx.2 ha n
  have hm := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le))
  apply hb.trans
  convert hm using 1
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp
  <;> ring

end WP.V5.DenseGeometry.EvaluationBridge
