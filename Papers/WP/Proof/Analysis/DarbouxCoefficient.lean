import Papers.WP.Proof.Volumes.PointMassFourier
import Papers.WP.Proof.Analysis.Taylor

/-! A uniform circle integral bound for the actual derivative gives a
one-sided Darboux coefficient bound at the boundary radius. -/
noncomputable section
namespace WP.Analysis
open Set Filter MeasureTheory
open scoped Topology

lemma realCoeff_derivative_exact (f : ℂ → ℂ) (n : ℕ) :
    realCoeff (deriv f) n = ((n:ℝ)+1)*realCoeff f (n+1) := by
  have h := congrArg (fun p : PowerSeries ℂ => (PowerSeries.coeff n p).re)
    (taylor_deriv (f := f))
  simpa only [taylor_coeff, PowerSeries.coeff_derivative, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
    Complex.one_re, Complex.one_im, zero_add, mul_zero, zero_mul, sub_zero,
    realCoeff, mul_comm] using h

lemma realCoeff_negative_exact (f : ℂ → ℂ) (n : ℕ) :
    realCoeff (fun z => -f z) n = -realCoeff f n := by
  have he : (fun z => -f z) = fun z => ((-1:ℝ):ℂ)*f z := by
    funext z
    simp
  rw [he, realCoeff_const_mul]
  ring

lemma realCoeff_lower_of_derivative_circle_integral
    (f : ℂ → ℂ) (ρ J : ℝ) (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ))
    (hcircle : ∀ r ∈ Ioo (ρ/2) ρ,
      (∫ θ : ℝ in (-Real.pi)..Real.pi,
        ‖deriv f ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖) ≤ J)
    (n : ℕ) :
    -(ρ*J/(2*Real.pi))/((n:ℝ)+1) ≤ realCoeff f (n+1)*ρ^(n+1) := by
  have hd : AnalyticOnNhd ℂ (fun z => -deriv f z) (Metric.ball 0 ρ) := by
    intro z hz
    exact (hf z hz).deriv.neg
  have hbound (r : ℝ) (hr : r ∈ Ioo (ρ/2) ρ) :
      -((n:ℝ)+1)*realCoeff f (n+1)*r^n ≤ J/(2*Real.pi) := by
    have hr0 : 0 < r := (half_pos hρ).trans hr.1
    have he := PositiveConvolution.realCoeff_circle_integral_bound
      (fun z => -deriv f z) ρ r hr0 hr.2 hd n
    simp only [realCoeff_negative_exact, realCoeff_derivative_exact, norm_neg] at he
    have hi := mul_le_mul_of_nonneg_left (hcircle r hr)
      (show 0 ≤ (2*Real.pi)⁻¹ by positivity)
    have hh := he.trans hi
    simpa only [neg_mul, div_eq_mul_inv, mul_comm J] using hh
  have hlim : -((n:ℝ)+1)*realCoeff f (n+1)*ρ^n ≤ J/(2*Real.pi) := by
    have hcont : Continuous (fun r : ℝ => -((n:ℝ)+1)*realCoeff f (n+1)*r^n) := by
      fun_prop
    have ht : Tendsto (fun r : ℝ => -((n:ℝ)+1)*realCoeff f (n+1)*r^n)
        (𝓝[<] ρ) (𝓝 (-((n:ℝ)+1)*realCoeff f (n+1)*ρ^n)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (half_lt_self hρ)).filter_mono nhdsWithin_le_nhds] with r hr hrhalf
    exact hbound r ⟨hrhalf,hr⟩
  have hm := mul_le_mul_of_nonneg_right hlim hρ.le
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr
  rw [pow_succ]
  convert neg_le_neg hm using 1 <;> ring

end WP.Analysis
