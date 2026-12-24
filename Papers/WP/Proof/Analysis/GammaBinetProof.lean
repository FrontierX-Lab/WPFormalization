import Papers.WP.Proof.Analysis.GammaBinetKernel
import Papers.WP.Proof.Analysis.GammaLaplaceProof

/-!
# Binet's Laplace formula for the logarithmic Stirling error

Legendre duplication and a half-shift instance of the independently proved
Gamma ratio integral give the same doubling equation for both expressions.
Their independently proved limits at infinity fix the normalization.
-/

noncomputable section
namespace WP.Analysis
open Real MeasureTheory Set Filter
open scoped Topology

/-- Absolute integrability and the sharp first bound for the Binet transform. -/
theorem gammaBinetKernel_laplace_bound (h : ℝ) (hh : 0 < h) :
    IntegrableOn (fun t : ℝ => exp (-h * t) * gammaBinetKernel t) (Ioi 0) ∧
      |∫ t in Ioi (0 : ℝ), exp (-h * t) * gammaBinetKernel t| ≤ 1 / (12 * h) := by
  have hm : AEStronglyMeasurable gammaBinetKernel (volume.restrict (Ioi 0)) := by
    have : Measurable gammaBinetKernel := by unfold gammaBinetKernel; fun_prop
    exact this.aestronglyMeasurable
  have hb := laplace_power_remainder_bound gammaBinetKernel (Ioi 0) measurableSet_Ioi
    (by rfl) 1 h (1 / 12) 0 (by norm_num) hh (by norm_num) hm
    (fun t ht => by simpa only [pow_zero, mul_one, Real.norm_eq_abs] using
      abs_gammaBinetKernel_le_one_div_twelve t ht)
  simpa only [sub_self, Real.rpow_zero, mul_one, smul_eq_mul, Nat.cast_zero,
    add_zero, Real.rpow_one, Real.Gamma_one, Real.norm_eq_abs, neg_mul,
    mul_one_div, div_div] using hb

/-- Doubling identity relating the Binet kernel to the half-shift ratio kernel. -/
theorem gammaBinetKernel_double (t : ℝ) (ht : 0 < t) :
    gammaBinetKernel t = (1 / 4) * gammaBinetKernel (t / 2) -
      (1 / 2) * External.gammaLogRatioKernel (1 / 2) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hepos : 1 < exp (t / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have he0 : exp (t / 2) ≠ 0 := (exp_pos _).ne'
  have he1 : exp (t / 2) - 1 ≠ 0 := by linarith
  have he2 : exp (t / 2) ^ 2 - 1 ≠ 0 := by nlinarith
  have he : exp t = exp (t / 2) ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have he' : exp (-t) = (exp (t / 2) ^ 2)⁻¹ := by rw [exp_neg, he]
  have hehalf : exp (-(1 / 2) * t) = (exp (t / 2))⁻¹ := by
    rw [show -(1 / 2) * t = -(t / 2) by ring, exp_neg]
  unfold gammaBinetKernel External.gammaLogRatioKernel
  rw [he, he', hehalf]
  field_simp
  ring

/-- The logarithmic error in the leading Stirling formula. -/
def gammaStirlingLogError (h : ℝ) : ℝ := log (Gamma h) - logGammaMain h

/-- Legendre duplication gives the exact doubling equation for the
Stirling error. -/
theorem gammaStirlingLogError_double (h : ℝ) (hh : 0 < h) :
    gammaStirlingLogError h = (1 / 2) * gammaStirlingLogError (2 * h) -
      (1 / 2) * gammaRatioLog (1 / 2) 0 h := by
  have hdup := congrArg log (Gamma_mul_Gamma_add_half_of_pos hh)
  rw [log_mul (Gamma_pos_of_pos hh).ne' (Gamma_pos_of_pos (by linarith)).ne',
    log_mul (mul_pos (Gamma_pos_of_pos (by positivity)) (rpow_pos_of_pos (by norm_num) _)).ne'
      (sqrt_pos.2 pi_pos).ne',
    log_mul (Gamma_pos_of_pos (by positivity)).ne' (rpow_pos_of_pos (by norm_num) _).ne',
    log_rpow (by norm_num : (0 : ℝ) < 2), log_sqrt pi_pos.le] at hdup
  unfold gammaStirlingLogError logGammaMain gammaRatioLog
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hh.ne', log_sqrt (by positivity),
    log_mul (by norm_num : (2 : ℝ) ≠ 0) pi_ne_zero]
  simp only [add_zero, sub_zero]
  linarith

/-- The Laplace transform of the actual Binet kernel. -/
def gammaBinetLaplace (h : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-h * t) * gammaBinetKernel t

/-- The Binet transform satisfies the same doubling equation as the
logarithmic Stirling error. -/
theorem gammaBinetLaplace_double (h : ℝ) (hh : 0 < h) :
    gammaBinetLaplace h = (1 / 2) * gammaBinetLaplace (2 * h) -
      (1 / 2) * gammaLogRatioLaplace (1 / 2) h := by
  have hi := (gammaBinetKernel_laplace_bound h hh).1
  obtain ⟨C, hC, hr⟩ := gammaLogRatioKernel_laplace_bound (1 / 2) (by norm_num)
  have hri := (hr h hh).1
  have hs : IntegrableOn (fun t : ℝ => exp (-h * t) * gammaBinetKernel (t / 2))
      (Ioi 0) := by
    apply ((hi.const_mul 4).add (hri.const_mul 2)).congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have hk := gammaBinetKernel_double t ht
    have hmul := congrArg (fun u : ℝ => exp (-h * t) * u) hk
    change 4 * (exp (-h * t) * gammaBinetKernel t) +
      2 * (exp (-h * t) * External.gammaLogRatioKernel (1 / 2) t) =
        exp (-h * t) * gammaBinetKernel (t / 2)
    nlinarith only [hmul]
  have hscale : (∫ t in Ioi (0 : ℝ), exp (-h * t) * gammaBinetKernel (t / 2)) =
      2 * gammaBinetLaplace (2 * h) := by
    have hs' := integral_comp_mul_left_Ioi
      (fun t : ℝ => exp (-(2 * h) * t) * gammaBinetKernel t) 0
      (b := (1 / 2 : ℝ)) (by norm_num)
    norm_num only [mul_zero, smul_eq_mul, one_div, inv_inv] at hs'
    unfold gammaBinetLaplace
    convert hs' using 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [show (1 / 2 : ℝ) * t = t / 2 by ring,
      show -(2 * h) * (t / 2) = -h * t by ring]
  unfold gammaBinetLaplace
  calc
    _ = ∫ t in Ioi (0 : ℝ),
        (1 / 4) * (exp (-h * t) * gammaBinetKernel (t / 2)) -
          (1 / 2) * (exp (-h * t) * External.gammaLogRatioKernel (1 / 2) t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [gammaBinetKernel_double t ht]
      ring
    _ = (1 / 4) * (∫ t in Ioi (0 : ℝ), exp (-h * t) * gammaBinetKernel (t / 2)) -
        (1 / 2) * gammaLogRatioLaplace (1 / 2) h := by
      rw [integral_sub (hs.const_mul _) (hri.const_mul _), integral_const_mul,
        integral_const_mul]
      rfl
    _ = _ := by rw [hscale]; unfold gammaBinetLaplace; ring

/-- The elementary real Stirling estimate supplies the normalization at infinity. -/
theorem gammaStirlingLogError_tendsto : Tendsto gammaStirlingLogError atTop (𝓝 0) := by
  have hz : Tendsto (fun h : ℝ => 8 / h) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (8 : ℝ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun h => abs_nonneg _)) ?_ hz
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with h hh
  exact logGamma_stirling_error h hh

/-- The Binet transform has the same normalization at infinity. -/
theorem gammaBinetLaplace_tendsto : Tendsto gammaBinetLaplace atTop (𝓝 0) := by
  have hz : Tendsto (fun h : ℝ => 1 / (12 * h)) atTop (𝓝 0) := by
    convert tendsto_inv_atTop_zero.const_mul (1 / 12 : ℝ) using 1 <;> simp [div_eq_mul_inv, mul_comm]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun h => abs_nonneg _)) ?_ hz
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
  exact (gammaBinetKernel_laplace_bound h (by linarith)).2

/-- Binet's Laplace representation, identified through duplication and the
independently proved large-argument limits. -/
theorem gammaStirlingLogError_eq_binet (h : ℝ) (hh : 0 < h) :
    gammaStirlingLogError h = gammaBinetLaplace h := by
  let F (x : ℝ) := gammaStirlingLogError x - gammaBinetLaplace x
  have hstep (x : ℝ) (hx : 0 < x) : F (2 * x) = 2 * F x := by
    have hG := gammaStirlingLogError_double x hx
    have hB := gammaBinetLaplace_double x hx
    have hR := gammaRatioLog_eq_laplace (1 / 2) x (by norm_num) hx
    dsimp [F]
    linarith
  have hconst (n : ℕ) : F ((2 : ℝ) ^ n * h) = (2 : ℝ) ^ n * F h := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, show (2 : ℝ) ^ n * 2 * h = 2 * ((2 : ℝ) ^ n * h) by ring,
        hstep _ (by positivity), ih]
      ring
  have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hy : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * h) atTop atTop := hp.atTop_mul_const hh
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa only [F, sub_zero] using gammaStirlingLogError_tendsto.sub gammaBinetLaplace_tendsto
  have hi := tendsto_inv_atTop_zero.comp hp
  have hlim : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ * F ((2 : ℝ) ^ n * h))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hi.mul (hF.comp hy)
  have heq : (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ * F ((2 : ℝ) ^ n * h)) = fun _ => F h := by
    funext n
    rw [hconst]
    field_simp
  rw [heq] at hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- The sharp first logarithmic Stirling remainder on the whole positive axis. -/
theorem logGamma_stirling_sharp_error (h : ℝ) (hh : 0 < h) :
    |log (Gamma h) - logGammaMain h| ≤ 1 / (12 * h) := by
  change |gammaStirlingLogError h| ≤ _
  rw [gammaStirlingLogError_eq_binet h hh]
  exact (gammaBinetKernel_laplace_bound h hh).2

end WP.Analysis
