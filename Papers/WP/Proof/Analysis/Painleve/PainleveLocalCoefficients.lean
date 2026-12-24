import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Convergent finite-point Taylor coefficients for the actual normalized equation
`u'' = 6 u² - 6 z`.  These coefficients have arbitrary complex initial data and
are distinct from the divergent zero-instanton expansion at infinity. -/
noncomputable section
namespace WP.Analysis.PainleveLocal

def forcing (z₀ : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then z₀ else if n = 1 then 1 else 0

def coefficient (z₀ a b : ℂ) : ℕ → ℂ
  | 0 => a
  | 1 => b
  | n + 2 =>
      (6 * (∑ j : Fin (n + 1),
        coefficient z₀ a b j * coefficient z₀ a b (n - j)) - 6 * forcing z₀ n) /
        (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ))
termination_by n => n
decreasing_by all_goals omega

@[simp] theorem coefficient_zero (z₀ a b : ℂ) : coefficient z₀ a b 0 = a := by
  rw [coefficient]

@[simp] theorem coefficient_one (z₀ a b : ℂ) : coefficient z₀ a b 1 = b := by
  rw [coefficient]

theorem coefficient_recursion (z₀ a b : ℂ) (n : ℕ) :
    (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)) * coefficient z₀ a b (n + 2) =
      6 * (∑ j : Fin (n + 1), coefficient z₀ a b j * coefficient z₀ a b (n - j)) -
        6 * forcing z₀ n := by
  rw [coefficient]
  have h₂ : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have h₁ : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  exact mul_div_cancel₀ _ (mul_ne_zero h₂ h₁)

def scale (z₀ a b : ℂ) : ℝ := 1 + ‖z₀‖ + ‖a‖ + ‖b‖

theorem scale_one_le (z₀ a b : ℂ) : 1 ≤ scale z₀ a b := by
  unfold scale
  linarith [norm_nonneg z₀, norm_nonneg a, norm_nonneg b]

theorem scale_pos (z₀ a b : ℂ) : 0 < scale z₀ a b :=
  lt_of_lt_of_le zero_lt_one (scale_one_le z₀ a b)

theorem forcing_norm_le (z₀ a b : ℂ) (n : ℕ) :
    ‖forcing z₀ n‖ ≤ scale z₀ a b * (4 * scale z₀ a b) ^ n := by
  have hm := scale_one_le z₀ a b
  have hm0 := scale_pos z₀ a b
  have hz : ‖z₀‖ ≤ scale z₀ a b := by unfold scale; linarith [norm_nonneg z₀, norm_nonneg a, norm_nonneg b]
  unfold forcing
  split_ifs with h₀ h₁
  · subst n; simpa using hz
  · subst n; simp only [norm_one, pow_one]; nlinarith
  · simp only [norm_zero]; positivity

theorem coefficient_norm_le (z₀ a b : ℂ) (n : ℕ) :
    ‖coefficient z₀ a b n‖ ≤ scale z₀ a b * (4 * scale z₀ a b) ^ n := by
  have hm := scale_one_le z₀ a b
  have hm0 := scale_pos z₀ a b
  have hB : 0 ≤ 4 * scale z₀ a b := by positivity
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp only [coefficient_zero, pow_zero, mul_one]
      unfold scale; linarith [norm_nonneg z₀, norm_nonneg a, norm_nonneg b]
    rcases n with _ | n
    · change ‖coefficient z₀ a b 1‖ ≤ scale z₀ a b * (4 * scale z₀ a b) ^ 1
      rw [coefficient_one, pow_one]
      have hb : ‖b‖ ≤ scale z₀ a b := by unfold scale; linarith [norm_nonneg z₀, norm_nonneg a, norm_nonneg b]
      nlinarith
    change ‖coefficient z₀ a b (n + 2)‖ ≤ _
    have hconv : ‖∑ j : Fin (n + 1),
        coefficient z₀ a b j * coefficient z₀ a b (n - j)‖ ≤
        (n + 1 : ℝ) * scale z₀ a b ^ 2 * (4 * scale z₀ a b) ^ n := by
      calc
        _ ≤ ∑ j : Fin (n + 1),
            ‖coefficient z₀ a b j * coefficient z₀ a b (n - j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (n + 1), scale z₀ a b ^ 2 * (4 * scale z₀ a b) ^ n := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          calc
            _ ≤ (scale z₀ a b * (4 * scale z₀ a b) ^ (j : ℕ)) *
                (scale z₀ a b * (4 * scale z₀ a b) ^ (n - j)) :=
              mul_le_mul (ih j (by omega)) (ih (n - j) (by omega))
                (norm_nonneg _) (by positivity)
            _ = _ := by
              rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by omega)]
              ring
        _ = _ := by simp; ring
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 1) := by positivity
    rw [coefficient, norm_div, norm_mul]
    rw [Complex.norm_natCast, Complex.norm_natCast]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    apply (div_le_iff₀ hden).2
    calc
      _ ≤ 6 * ((n + 1 : ℝ) * scale z₀ a b ^ 2 * (4 * scale z₀ a b) ^ n) +
          6 * (scale z₀ a b * (4 * scale z₀ a b) ^ n) := by
        calc
          _ ≤ ‖(6 : ℂ) * ∑ j : Fin (n + 1),
                coefficient z₀ a b j * coefficient z₀ a b (n - j)‖ +
              ‖(6 : ℂ) * forcing z₀ n‖ := norm_sub_le _ _
          _ = 6 * ‖∑ j : Fin (n + 1),
                coefficient z₀ a b j * coefficient z₀ a b (n - j)‖ +
              6 * ‖forcing z₀ n‖ := by simp
          _ ≤ _ := by gcongr; exact forcing_norm_le z₀ a b n
      _ ≤ _ := by
        have hm2 : scale z₀ a b ≤ scale z₀ a b ^ 2 := by nlinarith
        have hnum : 6 * ((n : ℝ) + 1) * scale z₀ a b ^ 2 +
            6 * scale z₀ a b ≤
            scale z₀ a b * (4 * scale z₀ a b) ^ 2 *
              (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
          have hsmall : 6 * scale z₀ a b ^ 2 + 6 * scale z₀ a b ≤
              scale z₀ a b * (4 * scale z₀ a b) ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hm2 hm0.le]
          have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith
          have hn2 : 1 ≤ (n : ℝ) + 2 := by linarith
          calc
            _ ≤ (6 * scale z₀ a b ^ 2 + 6 * scale z₀ a b) * ((n : ℝ) + 1) := by
              nlinarith
            _ ≤ (scale z₀ a b * (4 * scale z₀ a b) ^ 2) * ((n : ℝ) + 1) := by gcongr
            _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ scale z₀ a b *
              (4 * scale z₀ a b) ^ 2 * ((n : ℝ) + 1)) hn]
        convert mul_le_mul_of_nonneg_right hnum (pow_nonneg hB n) using 1 <;>
          ring_nf

end WP.Analysis.PainleveLocal
