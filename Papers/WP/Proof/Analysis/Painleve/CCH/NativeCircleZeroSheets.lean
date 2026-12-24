import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleZeroLimit

/-! A continuous auxiliary root of u+3, not a principal root on the whole
circle. Its sign change after one circuit determines the two zero-energy sheets. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

def circleZeroAuxRadicand (z : ℂ) : ℂ := 2 - circlePhase (-z)

def circleZeroAuxRoot (z : ℂ) : ℂ :=
  -I * exp (((Real.pi : ℂ) * I) * z) * sqrt (circleZeroAuxRadicand z)

def circleZeroRootCandidate (t : ℝ) : ℂ :=
  circleCoordinate (t : ℂ) * circleZeroAuxRoot (t : ℂ) / (Real.sqrt 3 : ℝ)

lemma circleZeroAuxRadicand_real_pos (t : ℝ) :
    0 < (circleZeroAuxRadicand (t : ℂ)).re := by
  have hh := (abs_le.mp ((abs_re_le_norm (circlePhase ((-t : ℝ) : ℂ))).trans_eq
    (circlePhase_real_norm (-t)))).2
  simp only [Complex.ofReal_neg] at hh
  change 0 < (2 : ℝ) - (circlePhase (-(t : ℂ))).re
  linarith

lemma circleZeroAuxRoot_square (t : ℝ) :
    circleZeroAuxRoot (t : ℂ) ^ 2 = circleCoordinate (t : ℂ) + 3 := by
  have hh : exp (((Real.pi : ℂ) * I) * (t : ℂ)) ^ 2 = circlePhase (t : ℂ) := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have hi : circlePhase (t : ℂ) * circlePhase (-(t : ℂ)) = 1 := by
    unfold circlePhase
    rw [← Complex.exp_add]
    simp
  have hs : sqrt (circleZeroAuxRadicand (t : ℂ)) ^ 2 =
      circleZeroAuxRadicand (t : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  unfold circleZeroAuxRoot
  rw [mul_pow, mul_pow, hh, hs]
  norm_num
  dsimp only [circleZeroAuxRadicand, circleCoordinate]
  linear_combination hi

lemma circleZeroAuxRoot_ne_zero (t : ℝ) : circleZeroAuxRoot (t : ℂ) ≠ 0 := by
  intro h
  have hh := circleZeroAuxRoot_square t
  rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  have hc := circleCoordinate_real_circle t
  have he : circleCoordinate (t : ℂ) = -3 := by linear_combination -hh
  rw [he] at hc
  norm_num at hc

lemma circleZeroAuxRoot_real_analytic (t : ℝ) :
    AnalyticAt ℂ circleZeroAuxRoot (t : ℂ) := by
  have hw : AnalyticAt ℂ circleZeroAuxRadicand (t : ℂ) := by
    unfold circleZeroAuxRadicand circlePhase
    fun_prop
  have hs := Complex.differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
    (Or.inl (circleZeroAuxRadicand_real_pos t))
  unfold circleZeroAuxRoot
  exact ((analyticAt_const.mul (by fun_prop)).mul (hs.comp hw))

lemma circleZeroAuxRoot_real_continuous :
    Continuous (fun t : ℝ => circleZeroAuxRoot (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (circleZeroAuxRoot_real_analytic t).continuousAt.comp
      Complex.continuous_ofReal.continuousAt

lemma circleZeroRootCandidate_continuous : Continuous circleZeroRootCandidate :=
  (circleCoordinate_real_continuous.mul circleZeroAuxRoot_real_continuous).div_const _

lemma circleZeroRootCandidate_square (t : ℝ) :
    circleZeroRootCandidate t ^ 2 = nativeCubic (circleCoordinate (t : ℂ)) 0 := by
  have hc : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  unfold circleZeroRootCandidate
  rw [div_pow, mul_pow, circleZeroAuxRoot_square, hc]
  unfold nativeCubic
  ring

lemma circleCoordinate_zero_iff_on_unit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    circleCoordinate (t : ℂ) = 0 ↔ t = 1 / 2 := by
  constructor
  · intro hh
    have hp : circlePhase (t : ℂ) = -1 := by
      unfold circleCoordinate at hh
      linear_combination -hh / 2
    rw [circlePhase, ← Complex.exp_pi_mul_I] at hp
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hp
    have hi := congrArg Complex.im hn
    norm_num [Complex.mul_im, Complex.mul_re] at hi
    have he : t = 1 / 2 + (n : ℝ) := by nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by
      have hlo : (-1 : ℝ) < (n : ℝ) := by linarith [ht.1]
      have hhi : (n : ℝ) < 1 := by linarith [ht.2]
      have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
      have hhi' : n < (1 : ℤ) := by exact_mod_cast hhi
      omega
    simpa [hn0] using he
  · rintro rfl
    norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    exact circleCoordinate_half

lemma circleZeroRootCandidate_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : t ≠ 1 / 2) : circleZeroRootCandidate t ≠ 0 := by
  unfold circleZeroRootCandidate
  exact div_ne_zero (mul_ne_zero
    (fun h => hne ((circleCoordinate_zero_iff_on_unit ht).mp h))
    (circleZeroAuxRoot_ne_zero t))
    (by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)))

lemma circleZeroAuxRoot_zero : circleZeroAuxRoot 0 = -I := by
  norm_num [circleZeroAuxRoot, circleZeroAuxRadicand, circlePhase_zero]

lemma circleZeroAuxRoot_one : circleZeroAuxRoot 1 = I := by
  have hp : circlePhase (-1) = 1 := by
    simpa only [neg_add_cancel, circlePhase_zero] using (circlePhase_periodic (-1)).symm
  norm_num [circleZeroAuxRoot, circleZeroAuxRadicand, hp, Complex.exp_pi_mul_I]

lemma circleLiftRoot_zero_base_im_neg : (circleLiftRoot 0 0).im < 0 := by
  have h65 : sqrt (65 / 12 : ℂ) = ((Real.sqrt (65 / 12 : ℝ) : ℝ) : ℂ) := by
    simpa using Complex.sqrt_of_nonneg (a := ((65 / 12 : ℝ) : ℂ)) (by
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 65 / 12))
  have h64 : sqrt (64 / 65 : ℂ) = ((Real.sqrt (64 / 65 : ℝ) : ℝ) : ℂ) := by
    simpa using Complex.sqrt_of_nonneg (a := ((64 / 65 : ℝ) : ℂ)) (by
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 64 / 65))
  have hr : circleFiberRatio 0 0 = (64 / 65 : ℂ) := by
    norm_num [circleFiberRatio, circleCoordinate_zero, nativeCubic, circleReference]
  rw [circleLiftRoot, circleReferenceRoot_zero, hr, h65, h64]
  norm_num only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] 
  have ha : 0 < Real.sqrt (65 / 12 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hb : 0 < Real.sqrt (64 / 65 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [mul_pos ha hb]

lemma circleLiftRoot_zero_base : circleLiftRoot 0 0 = -circleZeroRootCandidate 0 := by
  have hs := (circleLiftRoot_square 0 0).trans (circleZeroRootCandidate_square 0).symm
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with he | he
  · have hi := congrArg Complex.im he
    have hg : 0 < (circleZeroRootCandidate 0).im := by
      simp [circleZeroRootCandidate, circleCoordinate_zero, circleZeroAuxRoot_zero,
        Complex.div_im]
    have hn := circleLiftRoot_zero_base_im_neg
    norm_num only [Complex.ofReal_zero] at hi
    linarith
  · exact he

/-- The actual boundary lift is negative on the first auxiliary sheet. -/
theorem circleLiftRoot_zero_first_half {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2)) :
    circleLiftRoot 0 (t : ℂ) = -circleZeroRootCandidate t := by
  apply (isPreconnected_Ico.eq_of_sq_eq circleLiftRoot_zero_real_continuous.continuousOn
    circleZeroRootCandidate_continuous.neg.continuousOn
    (fun x _ => by simpa only [Pi.pow_apply, Pi.neg_apply, neg_sq] using
      (circleLiftRoot_square 0 x).trans (circleZeroRootCandidate_square x).symm)
    (fun {x} hx => neg_ne_zero.mpr (circleZeroRootCandidate_ne_zero
      ⟨hx.1, by linarith [hx.2]⟩ (by linarith [hx.2])))
    (show (0 : ℝ) ∈ Ico (0 : ℝ) (1 / 2) by norm_num) circleLiftRoot_zero_base) ht

/-- The second half uses the opposite auxiliary sheet, not the same principal root. -/
theorem circleLiftRoot_zero_second_half {t : ℝ} (ht : t ∈ Ioc (1 / 2 : ℝ) 1) :
    circleLiftRoot 0 (t : ℂ) = circleZeroRootCandidate t := by
  have hbase : circleLiftRoot 0 (1 : ℂ) = circleZeroRootCandidate 1 := by
    rw [show circleLiftRoot 0 (1 : ℂ) = circleLiftRoot 0 0 by
      simpa only [zero_add] using circleLiftRoot_periodic 0 0, circleLiftRoot_zero_base]
    simp [circleZeroRootCandidate, circleCoordinate_zero, circleCoordinate_one,
      circleZeroAuxRoot_zero, circleZeroAuxRoot_one, neg_div]
  apply (isPreconnected_Ioc.eq_of_sq_eq circleLiftRoot_zero_real_continuous.continuousOn
    circleZeroRootCandidate_continuous.continuousOn
    (fun x _ => (circleLiftRoot_square 0 x).trans (circleZeroRootCandidate_square x).symm)
    (fun {x} hx => circleZeroRootCandidate_ne_zero
      ⟨by linarith [hx.1], hx.2⟩ (by linarith [hx.1]))
    (show (1 : ℝ) ∈ Ioc (1 / 2 : ℝ) 1 by norm_num) hbase) ht

end WP.Analysis.PainleveNativeCircle
