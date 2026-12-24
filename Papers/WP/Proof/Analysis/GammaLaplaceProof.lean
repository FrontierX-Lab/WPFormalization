import Papers.WP.Proof.Analysis.GammaKernelGlobalRemainder
import Math.Analysis.FiniteWatson
import Papers.WP.Proof.Analysis.GammaFirstOrder
import Papers.WP.Proof.Analysis.GammaFrullani

/-! The shifted Gamma Laplace identity from its exact discrete recurrence. -/
noncomputable section
namespace WP.Analysis
open Real MeasureTheory Set Filter
open scoped Topology

/-- The actual real quotient kernel is bounded on the positive real ray. -/
theorem gammaLogRatioKernel_bounded (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → |External.gammaLogRatioKernel a t| ≤ C := by
  obtain ⟨C, B, hC, hB, hbound⟩ := gammaLogRatioKernel_global_taylor_bound a ha
  exact ⟨C, hC, fun t ht => by simpa using hbound 0 t ht⟩

/-- Uniform integrability and a `C/h` bound for the actual kernel, with the
same constant for every positive Laplace parameter. -/
theorem gammaLogRatioKernel_laplace_bound (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      IntegrableOn (fun t : ℝ => exp (-h * t) * External.gammaLogRatioKernel a t) (Ioi 0) ∧
      |∫ t in Ioi (0 : ℝ), exp (-h * t) * External.gammaLogRatioKernel a t| ≤ C / h := by
  obtain ⟨C, hC, hbound⟩ := gammaLogRatioKernel_bounded a ha
  refine ⟨C, hC, fun h hh => ?_⟩
  have hmeas : AEStronglyMeasurable (External.gammaLogRatioKernel a)
      (volume.restrict (Ioi 0)) := by
    have : Measurable (External.gammaLogRatioKernel a) := by
      unfold External.gammaLogRatioKernel
      fun_prop
    exact this.aestronglyMeasurable
  have hb := laplace_power_remainder_bound (External.gammaLogRatioKernel a) (Ioi 0)
    measurableSet_Ioi (by rfl) 1 h C 0 (by norm_num) hh hC.le hmeas
    (fun t ht => by simpa only [pow_zero, mul_one, Real.norm_eq_abs] using hbound t ht)
  simpa only [sub_self, Real.rpow_zero, mul_one, smul_eq_mul, Nat.cast_zero, add_zero,
    Real.rpow_one, Real.Gamma_one, Real.norm_eq_abs, neg_mul, mul_one_div] using hb

/-- The Laplace transform of the explicit quotient kernel. -/
def gammaLogRatioLaplace (a h : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-h * t) * External.gammaLogRatioKernel a t

/-- Multiplying the kernel by the exponential step cancels its apparent
singularity and leaves two Frullani integrands. -/
theorem gammaLogRatioKernel_step (a h t : ℝ) (ht : 0 < t) :
    exp (-h * t) * External.gammaLogRatioKernel a t -
        exp (-(h + 1) * t) * External.gammaLogRatioKernel a t =
      a * ((exp (-h * t) - exp (-(h + 1) * t)) / t) -
        ((exp (-h * t) - exp (-(h + a) * t)) / t) := by
  have hd : 1 - exp (-t) ≠ 0 := ne_of_gt (by
    have := Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)
    linarith)
  have he1 : exp (-(h + 1) * t) = exp (-h * t) * exp (-t) := by
    rw [← exp_add]
    congr 1
    ring
  have hea : exp (-(h + a) * t) = exp (-h * t) * exp (-a * t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he1, hea]
  unfold External.gammaLogRatioKernel
  field_simp

/-- The Laplace integral tends to zero along each positive real translate
of the natural numbers. -/
theorem gammaLogRatioLaplace_tendsto (a h : ℝ) (ha : 0 < a) (hh : 0 < h) :
    Tendsto (fun n : ℕ => gammaLogRatioLaplace a (h + n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := gammaLogRatioKernel_laplace_bound a ha
  have hden : Tendsto (fun n : ℕ => h + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop h tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp hden
  have hzero : Tendsto (fun n : ℕ => C / (h + n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using hinv.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hzero
  exact (hbound (h + n) (by positivity)).2

/-- The established leading Gamma ratio estimate supplies the matching
zero limit; no integral formula is used in this direction. -/
theorem gammaRatioLog_translate_tendsto (a b h : ℝ) :
    Tendsto (fun n : ℕ => gammaRatioLog a b (h + n)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => h + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop h tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp hden
  have hzero : Tendsto (fun n : ℕ => gammaRatioLogBound a b / (h + n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using hinv.const_mul (gammaRatioLogBound a b)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) ?_ hzero
  filter_upwards [hden.eventually (eventually_ge_atTop (max (2 * |a| + 4) (2 * |b| + 4)))]
    with n hn
  exact logGamma_ratio_error (h + n) a b ((le_max_left _ _).trans hn)
    ((le_max_right _ _).trans hn)

/-- Frullani integration gives the exact unit-step recurrence in the
Laplace parameter, with all integrands separately proved integrable. -/
theorem gammaLogRatioLaplace_step (a h : ℝ) (ha : 0 < a) (hh : 0 < h) :
    gammaLogRatioLaplace a (h + 1) - gammaLogRatioLaplace a h =
      log (1 + a / h) - a * log (1 + 1 / h) := by
  obtain ⟨C, hC, hbound⟩ := gammaLogRatioKernel_laplace_bound a ha
  have hi := (hbound h hh).1
  have hi1 := (hbound (h + 1) (by linarith)).1
  have hf1 := integrableOn_exp_neg_sub_exp_neg_div h (h + 1) hh (by linarith)
  have hfa := integrableOn_exp_neg_sub_exp_neg_div h (h + a) hh (by linarith)
  have hid : gammaLogRatioLaplace a h - gammaLogRatioLaplace a (h + 1) =
      a * log ((h + 1) / h) - log ((h + a) / h) := by
    unfold gammaLogRatioLaplace
    rw [← integral_sub hi hi1]
    calc
      _ = ∫ t in Ioi (0 : ℝ),
          a * ((exp (-h * t) - exp (-(h + 1) * t)) / t) -
            ((exp (-h * t) - exp (-(h + a) * t)) / t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact gammaLogRatioKernel_step a h t ht
      _ = _ := by
        rw [integral_sub (hf1.const_mul a) hfa, integral_const_mul,
          integral_Ioi_exp_neg_sub_exp_neg_div h (h + 1) hh (by linarith),
          integral_Ioi_exp_neg_sub_exp_neg_div h (h + a) hh (by linarith)]
  rw [show (h + 1) / h = 1 + 1 / h by field_simp,
    show (h + a) / h = 1 + a / h by field_simp] at hid
  linarith

/-- Equality of the Gamma and Laplace expressions follows from the common
unit-step recurrence and their independently proved zero limits. -/
theorem gammaRatioLog_eq_laplace (a h : ℝ) (ha : 0 < a) (hh : 0 < h) :
    gammaRatioLog a 0 h = gammaLogRatioLaplace a h := by
  let F (x : ℝ) := gammaRatioLog a 0 x - gammaLogRatioLaplace a x
  have hstep (x : ℝ) (hx : 0 < x) : F (x + 1) = F x := by
    have hG := gammaRatioLog_step a 0 x hx (by linarith) (by simpa using hx)
    have hL := gammaLogRatioLaplace_step a x ha hx
    simp only [zero_div, add_zero, log_one, sub_zero] at hG
    dsimp [F]
    linarith
  have hconst (n : ℕ) : F (h + n) = F h := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hstep (h + n) (by positivity), ih]
  have hlim : Tendsto (fun n : ℕ => F (h + n)) atTop (𝓝 0) := by
    simpa only [F, sub_zero] using
      (gammaRatioLog_translate_tendsto a 0 h).sub (gammaLogRatioLaplace_tendsto a h ha hh)
  have hzero : F h = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun n => (hconst n).symm)) hlim
  exact sub_eq_zero.mp hzero

/-- Exact shifted log-Gamma Laplace representation, including absolute
integrability, for every pair of positive real parameters. -/
theorem log_gamma_ratio_laplace_proved (h a : ℝ) (hh : 0 < h) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => exp (-h * t) * External.gammaLogRatioKernel a t) (Ioi 0) ∧
      log (Gamma (h + a)) - log (Gamma h) - a * log h =
        ∫ t in Ioi (0 : ℝ), exp (-h * t) * External.gammaLogRatioKernel a t := by
  obtain ⟨C, hC, hbound⟩ := gammaLogRatioKernel_laplace_bound a ha
  refine ⟨(hbound h hh).1, ?_⟩
  simpa only [gammaRatioLog, gammaLogRatioLaplace, add_zero, sub_zero] using
    gammaRatioLog_eq_laplace a h ha hh

end WP.Analysis
