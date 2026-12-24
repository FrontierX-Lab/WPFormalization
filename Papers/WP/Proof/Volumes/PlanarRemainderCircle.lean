import Papers.WP.Proof.Volumes.PlanarRemainder
import Papers.WP.Proof.Analysis.InverseSqrtCircle

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace WP.Analysis

lemma criticalRootParameter_circle (r θ : ℝ) :
    criticalRootParameter ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) =
      Complex.sqrt (1-((r/xCritical:ℝ):ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) := by
  unfold criticalRootParameter
  congr 1
  push_cast
  ring

lemma planarRemainder_derivative_circle_continuous (d : CriticalFoldData) (P : PsiTheory)
    (r : ℝ) (hr : r ∈ Ioo 0 xCritical) :
    Continuous (fun θ : ℝ => deriv (planarRemainder d P)
      ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have hn : ‖(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖ < xCritical := by
    simpa only [norm_mul,Complex.norm_of_nonneg hr.1.le,Complex.norm_exp_ofReal_mul_I,mul_one] using hr.2
  exact ((planarRemainder_analytic d P _ hn).deriv.continuousAt).comp (f := fun t : ℝ => (r:ℂ)*Complex.exp ((t:ℂ)*Complex.I))
    (by fun_prop : ContinuousAt (fun t : ℝ => (r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)) θ)

lemma planarRemainder_derivative_circle_integral (d : CriticalFoldData) (P : PsiTheory) :
    ∃ J : ℝ, 0 < J ∧ ∀ r : ℝ, r ∈ Ioo (xCritical/2) xCritical →
      (∫θ : ℝ in (-Real.pi)..Real.pi,
        ‖deriv (planarRemainder d P) ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖) ≤ J := by
  obtain ⟨C,hC,hbound⟩ := planarRemainder_global_derivative_bound d P
  obtain ⟨K,hK,hcircle⟩ := inverse_sqrt_circle_integral_uniform
  refine ⟨C*(2*Real.pi+K),mul_pos hC (by positivity),?_⟩
  intro r hr
  have hr0 : 0 < r := lt_trans (half_pos critical_x_pos) hr.1
  have hc := hcircle xCritical r critical_x_pos hr.1.le hr.2
  let w : ℝ → ℝ := fun θ =>
    1/‖Complex.sqrt (1-((r/xCritical:ℝ):ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖
  have hw : IntervalIntegrable w volume (-Real.pi) Real.pi := hc.1
  have hf : IntervalIntegrable (fun θ : ℝ =>
      ‖deriv (planarRemainder d P) ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖)
      volume (-Real.pi) Real.pi :=
    (planarRemainder_derivative_circle_continuous d P r ⟨hr0,hr.2⟩).norm.intervalIntegrable _ _
  have hg : IntervalIntegrable (fun θ => C*(1+w θ)) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_const.add hw).const_mul C
  have hi := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hf hg (by
    intro θ _
    have hn : ‖(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖ < xCritical := by
      simpa only [norm_mul,Complex.norm_of_nonneg hr0.le,Complex.norm_exp_ofReal_mul_I,mul_one] using hr.2
    simpa only [criticalRootParameter_circle,w] using hbound _ hn)
  apply hi.trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hw,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one,sub_neg_eq_add]
  have h := mul_le_mul_of_nonneg_left hc.2 hC.le
  dsimp [w] at *
  nlinarith

end WP.Analysis
