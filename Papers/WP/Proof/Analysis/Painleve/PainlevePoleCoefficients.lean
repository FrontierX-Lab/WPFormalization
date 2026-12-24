import Papers.WP.Proof.Analysis.Painleve.PainleveLocalCoefficients

/-! Actual regular-part coefficients for a movable double pole of normalized PI.
The fourth regular coefficient is the free resonant parameter. -/
noncomputable section
namespace WP.Analysis.PainlevePole

open WP.Analysis.PainleveLocal (forcing)

def coefficient (p c : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | 2 => (3 / 5 : ℂ) * p
  | 3 => 1
  | 4 => c
  | n + 5 =>
      (6 * ∑ j : Fin (n + 4), coefficient p c j * coefficient p c (n + 3 - j)) /
        (((n + 1 : ℕ) : ℂ) * ((n + 8 : ℕ) : ℂ))
termination_by n => n
decreasing_by all_goals omega

@[simp] theorem coefficient_zero (p c : ℂ) : coefficient p c 0 = 0 := by rw [coefficient]
@[simp] theorem coefficient_one (p c : ℂ) : coefficient p c 1 = 0 := by rw [coefficient]
@[simp] theorem coefficient_two (p c : ℂ) : coefficient p c 2 = (3 / 5 : ℂ) * p := by rw [coefficient]
@[simp] theorem coefficient_three (p c : ℂ) : coefficient p c 3 = 1 := by rw [coefficient]
@[simp] theorem coefficient_four (p c : ℂ) : coefficient p c 4 = c := by rw [coefficient]

theorem coefficient_step (p c : ℂ) (n : ℕ) :
    (((n + 1 : ℕ) : ℂ) * ((n + 8 : ℕ) : ℂ)) * coefficient p c (n + 5) =
      6 * ∑ j : Fin (n + 4), coefficient p c j * coefficient p c (n + 3 - j) := by
  rw [coefficient]
  have h₁ : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have h₈ : ((n + 8 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 8 ≠ 0)
  exact mul_div_cancel₀ _ (mul_ne_zero h₁ h₈)

/-- The exact regular-part recurrence, including the resonant coefficient where
both sides vanish. It is not a formal-series replacement for a solution. -/
theorem coefficient_recursion (p c : ℂ) (n : ℕ) :
    ((((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)) - 12) * coefficient p c (n + 2) =
      6 * (∑ j : Fin (n + 1), coefficient p c j * coefficient p c (n - j)) -
        6 * forcing p n := by
  rcases n with _ | n
  · norm_num [coefficient, forcing, Fin.sum_univ_succ]; ring
  rcases n with _ | n
  · norm_num [coefficient, forcing, Fin.sum_univ_succ]
  rcases n with _ | n
  · norm_num [coefficient, forcing, Fin.sum_univ_succ]
  have h := coefficient_step p c n
  convert h using 1
  · congr 1
    push_cast
    ring
  · simp [forcing]

def scale (p c : ℂ) : ℝ := 1 + ‖p‖ + ‖c‖

theorem scale_one_le (p c : ℂ) : 1 ≤ scale p c := by
  unfold scale
  linarith [norm_nonneg p, norm_nonneg c]

theorem scale_pos (p c : ℂ) : 0 < scale p c := lt_of_lt_of_le zero_lt_one (scale_one_le p c)

/-- A geometric majorant for the actual pole-chart regular part. -/
theorem coefficient_norm_le (p c : ℂ) (n : ℕ) :
    ‖coefficient p c n‖ ≤ scale p c * (4 * scale p c) ^ n := by
  have hm := scale_one_le p c
  have hm0 := scale_pos p c
  have hp : ‖p‖ ≤ scale p c := by unfold scale; linarith [norm_nonneg c]
  have hc : ‖c‖ ≤ scale p c := by unfold scale; linarith [norm_nonneg p]
  have hB : 1 ≤ 4 * scale p c := by linarith
  have hbase : ∀ k : ℕ, scale p c ≤ scale p c * (4 * scale p c) ^ k := by
    intro k
    have hpow := one_le_pow₀ hB (n := k)
    nlinarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · interval_cases n
      · simpa using (hbase 0).trans' hm0.le
      · simpa using (hbase 1).trans' hm0.le
      · norm_num [coefficient, norm_mul]
        nlinarith [hbase 2, norm_nonneg p]
      · simpa using hm.trans (hbase 3)
      · simpa using hc.trans (hbase 4)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ n)
    have hconv : ‖∑ j : Fin (k + 4), coefficient p c j * coefficient p c (k + 3 - j)‖ ≤
        (k + 4 : ℝ) * scale p c ^ 2 * (4 * scale p c) ^ (k + 3) := by
      calc
        _ ≤ ∑ j : Fin (k + 4), ‖coefficient p c j * coefficient p c (k + 3 - j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (k + 4), scale p c ^ 2 * (4 * scale p c) ^ (k + 3) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          calc
            _ ≤ (scale p c * (4 * scale p c) ^ (j : ℕ)) *
                (scale p c * (4 * scale p c) ^ (k + 3 - j)) :=
              mul_le_mul (ih j (by omega)) (ih (k + 3 - j) (by omega))
                (norm_nonneg _) (by positivity)
            _ = _ := by
              rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by omega)]
              ring
        _ = _ := by simp; ring
    rw [show 5 + k = k + 5 by omega, coefficient, norm_div, norm_mul, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    apply (div_le_iff₀ (by positivity : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 8))).2
    norm_num only [Complex.norm_ofNat]
    calc
      _ ≤ 6 * ((k + 4 : ℝ) * scale p c ^ 2 * (4 * scale p c) ^ (k + 3)) := by gcongr
      _ ≤ _ := by
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hden : (k : ℝ) + 4 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 8) := by nlinarith
        have hconst : 6 * scale p c ^ 2 ≤ scale p c * (4 * scale p c) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hm hm0.le,
            mul_nonneg (sq_nonneg (scale p c)) (sub_nonneg.mpr hm)]
        have hn := mul_le_mul hden hconst (by positivity : 0 ≤ 6 * scale p c ^ 2)
          (by positivity : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 8))
        have hh := mul_le_mul_of_nonneg_right hn
          (by positivity : 0 ≤ (4 * scale p c) ^ (k + 3))
        convert hh using 1 <;> ring_nf

end WP.Analysis.PainlevePole
