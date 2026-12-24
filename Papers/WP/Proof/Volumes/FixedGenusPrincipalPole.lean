import Papers.WP.Proof.Volumes.PlanarRemainder
import Papers.WP.Proof.Analysis.InverseSquareRootCoefficients
import Papers.WP.Proof.Analysis.DarbouxCoefficient

/-! Coefficient lower bounds for the integer and half-integer critical powers. -/

noncomputable section
open Filter
open scoped Topology
namespace WP.FixedGenus
open WP.Analysis

def principalPole (k : ℕ) (z : ℂ) : ℂ := (criticalRootParameter z)⁻¹ ^ k

lemma principalPole_analytic (k : ℕ) (z : ℂ) (hz : ‖z‖ < xCritical) :
    AnalyticAt ℂ (principalPole k) z :=
  ((criticalRootParameter_analytic z hz).inv (criticalRootParameter_ne_zero z hz)).pow _

lemma principalPole_deriv (k : ℕ) (z : ℂ) (hz : ‖z‖ < xCritical) :
    deriv (principalPole k) z = ((k : ℂ) / (2 * xCritical)) * principalPole (k + 2) z := by
  have ht := criticalRootParameter_ne_zero z hz
  have hr : (xCritical : ℂ) ≠ 0 := by exact_mod_cast critical_x_pos.ne'
  have h := ((criticalRootParameter_hasDerivAt z hz).inv ht).pow k
  change HasDerivAt (principalPole k) _ z at h
  rw [h.deriv]
  by_cases hk : k = 0
  · subst k
    simp [principalPole]
  · have hnum : k + 2 = (k - 1) + 3 := by omega
    simp only [principalPole, hnum, pow_add, inv_pow]
    field_simp
    change (criticalRootParameter z)⁻¹ ^ (k - 1) * (criticalRootParameter z) ^ (k - 1) = 1
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht)]

lemma principalPole_coeff_step (k n : ℕ) (hk : 0 < k) :
    realCoeff (principalPole (k + 2)) n * xCritical ^ n =
      ((2 * ((n : ℝ) + 1)) / (k : ℝ)) *
        (realCoeff (principalPole k) (n + 1) * xCritical ^ (n + 1)) := by
  have he : deriv (principalPole k) =ᶠ[𝓝 0] fun z => (((k : ℝ) / (2 * xCritical) : ℝ) : ℂ) *
      principalPole (k + 2) z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) critical_x_pos] with z hz
    rw [principalPole_deriv k z (by simpa using hz)]
    push_cast
    rfl
  have hc : realCoeff (deriv (principalPole k)) n =
      ((k : ℝ) / (2 * xCritical)) * realCoeff (principalPole (k + 2)) n := by
    unfold realCoeff
    rw [WP.coeff, he.iteratedDeriv_eq]
    exact realCoeff_const_mul _ _ _
  rw [realCoeff_derivative_exact] at hc
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [pow_succ]
  field_simp [hkR, critical_x_pos.ne'] at hc ⊢
  linear_combination -hc

private lemma principalPole_one_lower (n : ℕ) :
    (1 / 2 : ℝ) * ((n : ℝ) + 2) ^ (-1 / 2 : ℝ) ≤
      realCoeff (principalPole 1) n * xCritical ^ n := by
  have h := inverseSquareRoot_scaled_coeff_lower xCritical critical_x_pos n
  have hp : 0 < xCritical ^ n := pow_pos critical_x_pos n
  have he : principalPole 1 = fun z => (Complex.sqrt (1 - z / (xCritical : ℂ)))⁻¹ := by
    funext z
    simp [principalPole, criticalRootParameter]
  rw [← he] at h
  have hl := mul_le_mul_of_nonneg_right h hp.le
  have hscale : xCritical⁻¹ ^ n / (2 * Real.sqrt ((n : ℝ) + 1)) * xCritical ^ n =
      1 / (2 * Real.sqrt ((n : ℝ) + 1)) := by
    rw [inv_pow]
    field_simp
  rw [hscale] at hl
  apply le_trans _ hl
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow]
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hm := Real.sqrt_le_sqrt (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2)
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp [hs2.ne']
  linarith

private lemma reciprocal_line_coeff (n : ℕ) : realCoeff (fun z : ℂ => (1 - z)⁻¹) n = 1 := by
  have h := hasFPowerSeriesOnBall_inverse_one_sub ℂ ℂ
  rw [formalMultilinearSeries_geometric_eq_ofScalars] at h
  have h' : HasFPowerSeriesOnBall (fun z : ℂ => (1 - z)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ (fun _ => (1 : ℂ))) 0 1 := by
    simpa only [Ring.inverse_eq_inv] using h
  have hf := h'.factorial_smul (1 : ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hf
  have he : iteratedDeriv n (fun z : ℂ => (1 - z)⁻¹) 0 = (n.factorial : ℂ) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, nsmul_eq_mul] using hf.symm
  unfold realCoeff WP.coeff
  rw [he, div_self (by exact_mod_cast Nat.factorial_ne_zero n)]
  simp

private lemma principalPole_two_lower (n : ℕ) :
    (1 : ℝ) ≤ realCoeff (principalPole 2) n * xCritical ^ n := by
  have he : principalPole 2 = fun z : ℂ => (1 - ((xCritical⁻¹ : ℝ) : ℂ) * z)⁻¹ := by
    funext z
    rw [principalPole, inv_pow, criticalRootParameter_sq]
    push_cast
    congr 2
    ring
  rw [he, realCoeff_comp_mul_left (fun z : ℂ => (1 - z)⁻¹) xCritical⁻¹ n,
    reciprocal_line_coeff, mul_one, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ critical_x_pos.ne')]

private lemma shifted_rpow_lower (β : ℝ) (n : ℕ) :
    min 1 ((2 : ℝ) ^ β) * ((n : ℝ) + 2) ^ β ≤ ((n : ℝ) + 3) ^ β := by
  let y := (n : ℝ) + 2
  let q := (y + 1) / y
  have hy : 0 < y := by dsimp [y]; positivity
  have hq₁ : 1 ≤ q := by
    apply (le_div_iff₀ hy).mpr
    simp
  have hq₂ : q ≤ 2 := by
    apply (div_le_iff₀ hy).mpr
    dsimp [y]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq : 0 ≤ q := zero_le_one.trans hq₁
  have hpow : min 1 ((2 : ℝ) ^ β) ≤ q ^ β := by
    by_cases hb : 0 ≤ β
    · exact (min_le_left _ _).trans (Real.one_le_rpow hq₁ hb)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hq₁) hq₂ (le_of_not_ge hb))
  have he : q * y = (n : ℝ) + 3 := by
    dsimp [q, y]
    field_simp
    ring
  rw [← he, Real.mul_rpow hq hy.le]
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hy.le _)

/-- The positive real Taylor coefficients of the critical pole grow at
least at their natural power scale. -/
theorem principalPole_coeff_lower (k : ℕ) (hk : 1 ≤ k) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ,
      b * ((n : ℝ) + 2) ^ ((k : ℝ) / 2 - 1) ≤ realCoeff (principalPole k) n * xCritical ^ n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases eq_or_lt_of_le hk with rfl | hk
      · refine ⟨1 / 2, by norm_num, fun n => ?_⟩
        norm_num only [Nat.cast_one, show (1 : ℝ) / 2 - 1 = -1 / 2 by ring]
        simpa only [neg_div] using principalPole_one_lower n
      rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk₂
      · refine ⟨1, by norm_num, fun n => ?_⟩
        norm_num only [Nat.cast_ofNat, show (2 : ℝ) / 2 - 1 = 0 by ring, Real.rpow_zero, mul_one]
        exact principalPole_two_lower n
      let m := k - 2
      have hm : 1 ≤ m := by dsimp [m]; omega
      have hmk : m < k := by dsimp [m]; omega
      have hk_eq : k = m + 2 := by dsimp [m]; omega
      obtain ⟨b, hb, hbase⟩ := ih m hmk hm
      let β := (m : ℝ) / 2 - 1
      let c := min 1 ((2 : ℝ) ^ β)
      have hc : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
      have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      refine ⟨b * c / m, by positivity, fun n => ?_⟩
      have hβ : (k : ℝ) / 2 - 1 = β + 1 := by rw [hk_eq]; push_cast; dsimp [β]; ring
      have hshift := shifted_rpow_lower β n
      have hbase' : b * ((n : ℝ) + 3) ^ β ≤
          realCoeff (principalPole m) (n + 1) * xCritical ^ (n + 1) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 2 = 3 by norm_num, β]
          using hbase (n + 1)
      have hk₀ : 0 < (n : ℝ) + 2 := by positivity
      have hn : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsmall : b * c * ((n : ℝ) + 2) ^ β ≤
          realCoeff (principalPole m) (n + 1) * xCritical ^ (n + 1) := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hshift hb.le).trans hbase'
      rw [hβ, Real.rpow_add hk₀, Real.rpow_one, hk_eq, principalPole_coeff_step _ _ (by omega)]
      calc
        _ = (((n : ℝ) + 2) / (m : ℝ)) * (b * c * ((n : ℝ) + 2) ^ β) := by ring
        _ ≤ _ := by
          apply mul_le_mul (div_le_div_of_nonneg_right hn hmR.le) hsmall (by positivity) (by positivity)

end WP.FixedGenus
