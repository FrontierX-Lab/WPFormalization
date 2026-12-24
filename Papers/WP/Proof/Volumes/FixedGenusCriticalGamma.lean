import Papers.WP.Proof.Volumes.FixedGenusPrincipalPole
import Papers.WP.Proof.Analysis.GammaRatio

/-! Exact Taylor coefficients of the critical poles, with their fixed-shift Gamma estimate. -/

noncomputable section
open Filter
open scoped Topology
namespace WP.FixedGenus
open WP.Analysis

private lemma principalPole_one_gamma (n : ℕ) :
    realCoeff (principalPole 1) n * xCritical ^ n =
      Real.Gamma ((n : ℝ) + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma ((n : ℝ) + 1)) := by
  have hscale : realCoeff (principalPole 1) n * xCritical ^ n = realCoeff inverseSquareRoot n := by
    have he : principalPole 1 = fun z => (Complex.sqrt (1-z/(xCritical:ℂ)))⁻¹ := by
      funext z
      simp [principalPole, criticalRootParameter]
    rw [he, inverseSquareRoot_scaled_coeff, inv_pow, mul_comm ((xCritical^n)⁻¹), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ critical_x_pos.ne'), mul_one]
  rw [hscale]
  clear hscale
  induction n with
  | zero =>
    rw [inverseSquareRoot_coeff_zero]
    norm_num [Real.Gamma_one, ne_of_gt (Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num))]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hg : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hgn : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hstep : realCoeff inverseSquareRoot (n + 1) =
        ((2 * (n : ℝ) + 1) * realCoeff inverseSquareRoot n) / (2 * (n : ℝ) + 2) := by
      apply (eq_div_iff (by positivity : 2 * (n : ℝ) + 2 ≠ 0)).mpr
      simpa only [mul_comm] using inverseSquareRoot_coeff_recurrence n
    rw [hstep, ih]
    push_cast
    rw [show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one h2, Real.Gamma_add_one h1]
    field_simp [hg, hgn, h1]

private lemma principalPole_two_gamma (n : ℕ) :
    realCoeff (principalPole 2) n * xCritical ^ n = 1 := by
  have h := hasFPowerSeriesOnBall_inverse_one_sub ℂ ℂ
  rw [formalMultilinearSeries_geometric_eq_ofScalars] at h
  have h' : HasFPowerSeriesOnBall (fun z : ℂ => (1 - z)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ (fun _ => (1 : ℂ))) 0 1 := by
    simpa only [Ring.inverse_eq_inv] using h
  have hf := h'.factorial_smul (1 : ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hf
  have he : iteratedDeriv n (fun z : ℂ => (1 - z)⁻¹) 0 = (n.factorial : ℂ) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, nsmul_eq_mul] using hf.symm
  have hc : realCoeff (fun z : ℂ => (1 - z)⁻¹) n = 1 := by
    unfold realCoeff WP.coeff
    rw [he, div_self (by exact_mod_cast Nat.factorial_ne_zero n)]
    simp
  have he : principalPole 2 = fun z : ℂ => (1 - ((xCritical⁻¹ : ℝ) : ℂ) * z)⁻¹ := by
    funext z
    rw [principalPole, inv_pow, criticalRootParameter_sq]
    push_cast
    congr 2
    ring
  rw [he, realCoeff_comp_mul_left (fun z : ℂ => (1 - z)⁻¹) xCritical⁻¹ n,
    hc, mul_one, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ critical_x_pos.ne')]

/-- Exact binomial coefficient for integer and half-integer poles. -/
theorem principalPole_coeff_gamma (k : ℕ) (hk : 0 < k) (n : ℕ) :
    realCoeff (principalPole k) n * xCritical ^ n =
      Real.Gamma ((n : ℝ) + (k : ℝ) / 2) /
        (Real.Gamma ((k : ℝ) / 2) * Real.Gamma ((n : ℝ) + 1)) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk
    · simpa only [Nat.cast_one] using principalPole_one_gamma n
    rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk₂
    · rw [principalPole_two_gamma]
      norm_num [Real.Gamma_one]
      apply (div_self _).symm
      exact (Real.Gamma_pos_of_pos (by positivity)).ne'
    let m := k - 2
    have hmk : m < k := by dsimp [m]; omega
    have hm : 0 < m := by dsimp [m]; omega
    have hk_eq : k = m + 2 := by dsimp [m]; omega
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hg : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgn : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hn).ne'
    rw [hk_eq, principalPole_coeff_step m n hm, ih m hmk hm (n + 1)]
    push_cast
    rw [show ((m : ℝ) + 2) / 2 = (m : ℝ) / 2 + 1 by ring,
      show (n : ℝ) + 1 + (m : ℝ) / 2 = (n : ℝ) + ((m : ℝ) / 2 + 1) by ring,
      Real.Gamma_add_one (show (m : ℝ) / 2 ≠ 0 by positivity), Real.Gamma_add_one hn.ne']
    field_simp [hmR.ne', hn.ne', hg, hgn]

lemma principalPole_four_exact (n : ℕ) :
    realCoeff (principalPole 4) n * xCritical ^ n = (n : ℝ) + 1 := by
  rw [principalPole_coeff_gamma 4 (by decide)]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  have hg : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  norm_num [show (4 : ℝ) / 2 = 2 by norm_num]
  rw [show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring, Real.Gamma_add_one h]
  field_simp [hg]

lemma principalPole_five_normalized_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |realCoeff (principalPole 5) n * xCritical ^ n / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) -
        (Real.Gamma (5 / 2))⁻¹| ≤ C / ((n : ℝ) + 1) := by
  obtain ⟨C, x₀, hC, hx₀, h⟩ := gamma_ratio_relative_error (3 / 2) 0
  let J := Real.Gamma (5 / 2)
  have hJ : 0 < J := Real.Gamma_pos_of_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine ⟨C / J, div_pos hC hJ, ?_⟩
  filter_upwards [ht.eventually_ge_atTop x₀] with n hn
  let x := (n : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hΓ : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hp : x ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hn' := h x hn
  norm_num only [add_zero, sub_zero] at hn'
  change |Real.Gamma (x + 3 / 2) / (Real.Gamma x * x ^ (3 / 2 : ℝ)) - 1| ≤ C / x at hn'
  rw [principalPole_coeff_gamma 5 (by decide)]
  norm_num only [Nat.cast_ofNat]
  change |Real.Gamma ((n : ℝ) + 5 / 2) / (J * Real.Gamma x) / x ^ (3 / 2 : ℝ) -
    J⁻¹| ≤ C / J / x
  have harg : (n : ℝ) + 5 / 2 = x + 3 / 2 := by dsimp [x]; ring
  rw [harg, show Real.Gamma (x + 3 / 2) / (J * Real.Gamma x) / x ^ (3 / 2 : ℝ) - J⁻¹ =
    (Real.Gamma (x + 3 / 2) / (Real.Gamma x * x ^ (3 / 2 : ℝ)) - 1) / J by
      field_simp [hJ.ne', hΓ, hp]]
  rw [abs_div, abs_of_pos hJ, div_right_comm C]
  exact div_le_div_of_nonneg_right hn' hJ.le

end WP.FixedGenus
