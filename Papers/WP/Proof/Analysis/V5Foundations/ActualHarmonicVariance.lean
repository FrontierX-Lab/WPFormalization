import Papers.WP.Proof.Analysis.HarmonicL1
import Papers.WP.Proof.Analysis.KernelWeightMoments
import Papers.WP.Proof.Statements.Marked
/-! Both exact source variance normalizations on the actual closed normalized
kernel family. No physical first-root substitution is made at critical Y. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsVarianceProof
open Set Filter
open scoped Topology

lemma constant_div_second (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) (hz : f z ≠ 0) :
    deriv (deriv (fun w => f z/f w)) z =
      2*(deriv f z)^2/(f z)^2-deriv (deriv f) z/f z := by
  have hne : ∀ᶠ w in 𝓝 z, f w ≠ 0 := (hf z).continuousAt.eventually_ne hz
  have he : deriv (fun w => f z/f w) =ᶠ[𝓝 z]
      (fun w => -(f z)*deriv f w/(f w)^2) := by
    filter_upwards [hne] with w hw
    have h := (hasDerivAt_const w (f z)).div (hf w).hasDerivAt hw
    change HasDerivAt (fun u => f z/f u) _ w at h
    rw [h.deriv]
    ring
  have hd := (((hf.deriv z).hasDerivAt).const_mul (-(f z))).div
    (((hf z).hasDerivAt).pow 2) (pow_ne_zero 2 hz)
  dsimp only [Pi.pow_apply] at hd
  rw [(hd.congr_of_eventuallyEq he).deriv]
  field_simp [hz]
  ring

lemma variance_barH_exact (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀) :
    harmonicVariance Y = 15/4-(iteratedDeriv 2 (barH Y) 1).re/(barH Y 1).re := by
  have hH : barH Y 1 ≠ 0 := Analysis.barH_zero_free_unit Y hY 1 (by norm_num)
  have hker := normalized_kernel_identity Y hY 1
  rw [Analysis.barK_one_zero Y hY] at hker
  have hfirst : deriv (barH Y) 1 = -(3/2:ℂ)*barH Y 1 := by
    linear_combination -(3/2:ℂ)*hker
  have hsecond := constant_div_second (barH Y) (barH_differentiable Y) 1 hH
  have hv := Analysis.harmonicVariance_complex_formula Y hY
  change (harmonicVariance Y:ℂ) =
    deriv (harmonicPGF Y) 1+deriv (deriv (fun w => barH Y 1/barH Y w)) 1-9/4 at hv
  rw [Analysis.harmonicPGF_deriv_one Y hY,hsecond,hfirst] at hv
  have he : (harmonicVariance Y:ℂ) = (15/4:ℂ)-deriv (deriv (barH Y)) 1/barH Y 1 := by
    rw [hv]
    field_simp [hH]
    ring
  have hreal : barH Y 1 = ((barH Y 1).re:ℂ) := by
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im,Analysis.barH_one_im_zero]
  rw [hreal] at he
  have hre := congrArg Complex.re he
  simpa only [Complex.ofReal_re,Complex.sub_re,Complex.div_ofReal_re,
    show ((15/4:ℂ).re)=(15/4:ℝ) by norm_num,iteratedDeriv_succ,iteratedDeriv_zero] using hre

lemma barK_deriv_variance (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀) :
    (deriv (barK Y) 1).re = -(2/3:ℝ)*(barH Y 1).re*harmonicVariance Y := by
  have hd := ((barH_differentiable Y) 1).hasDerivAt.add
    (((hasDerivAt_id (1:ℂ)).mul ((barH_differentiable Y).deriv 1).hasDerivAt).const_mul (2/3:ℂ))
  have he : (fun w : ℂ => barH Y w+(2/3:ℂ)*(w*deriv (barH Y) w)) = barK Y := by
    funext w
    rw [normalized_kernel_identity Y hY w]
    ring
  change HasDerivAt (fun w : ℂ => barH Y w+(2/3:ℂ)*(w*deriv (barH Y) w)) _ 1 at hd
  rw [he] at hd
  have hder := congrArg Complex.re hd.deriv
  have hker := congrArg Complex.re (normalized_kernel_identity Y hY 1)
  rw [Analysis.barK_one_zero Y hY] at hker
  norm_num [Complex.add_re,Complex.mul_re] at hder hker
  have hv := variance_barH_exact Y hY
  have hH := Analysis.barH_one_re_pos Y hY
  have hv' : harmonicVariance Y*(barH Y 1).re =
      (15/4:ℝ)*(barH Y 1).re-(deriv (deriv (barH Y)) 1).re := by
    rw [hv]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    field_simp
  nlinarith [hder,hker,hv']

theorem harmonic_variance_moment_identity_proved (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    harmonicVariance Y = 15/4-(iteratedDeriv 2 (barH Y) 1).re/(barH Y 1).re ∧
      harmonicVariance Y = 1/(2*A Y*Theta Y) := by
  refine ⟨variance_barH_exact Y hY,?_⟩
  have hH := Analysis.barH_one_re_pos Y hY
  have hvar := Analysis.harmonicVariance_pos Y hY
  rw [Theta,Analysis.theta_sum_kernel_deriv Y hY,barK_deriv_variance Y hY,A]
  field_simp [hH.ne',hvar.ne']

end WP.V5.FoundationsVarianceProof
