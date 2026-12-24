import Mathlib

/-! The literal finite factorial-ratio component in Appendix S. This proof uses
only natural factorial monotonicity and positive real division. In particular
it does not import the public numerical statement containing the old admission. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving

/-- Exact original sublinear ratio, including zero loss and every valid natural
subtraction. The genus and loss domain are unchanged. -/
theorem sublinear_factorial_ratio_component_proved (g Δ j : ℕ)
    (hg : 2 ≤ g) (hsmall : Δ + j ≤ g - 2) :
    (((2 * g - 2 - Δ - j).factorial : ℝ) / ((2 * g - 2).factorial : ℝ)) ≤
      (g : ℝ) ^ (-(Δ + j : ℕ) : ℤ) := by
  have hsum : (2 * g - 2 - Δ - j) + (Δ + j) = 2 * g - 2 := by omega
  have hbase : g ≤ 2 * g - 2 - Δ - j + 1 := by omega
  have hnat : (2 * g - 2 - Δ - j).factorial * g ^ (Δ + j) ≤
      (2 * g - 2).factorial := by
    calc
      _ ≤ (2 * g - 2 - Δ - j).factorial *
          (2 * g - 2 - Δ - j + 1) ^ (Δ + j) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
      _ ≤ _ := by
        simpa only [hsum] using
          (@Nat.factorial_mul_pow_le_factorial (2 * g - 2 - Δ - j) (Δ + j))
  have hreal : ((2 * g - 2 - Δ - j).factorial : ℝ) * (g : ℝ) ^ (Δ + j) ≤
      ((2 * g - 2).factorial : ℝ) := by exact_mod_cast hnat
  have hgenus : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hfactorial : (0 : ℝ) < ((2 * g - 2).factorial : ℝ) := by positivity
  rw [zpow_neg, zpow_natCast, ← one_div]
  apply (div_le_div_iff₀ hfactorial (pow_pos hgenus _)).2
  simpa only [one_mul] using hreal

/-- Appendix S, Step 3. The pattern relations give the ranges used for (S.8)
and the exact factorial bound (S.9) under the genus hypothesis.
The absolute constant can be taken to be four for this step. -/
theorem sublinear_factorial_ratio_source (g n r m b w B K Δ : ℕ)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hw : 1 ≤ w) (hwb : w ≤ b)
    (hbm : b ≤ m + 2) (hdeficit : Δ + B = m + b)
    (hK : K + Δ = 2 * g - 2) (hgenus : 4 * (n + (r + m) ^ 2) ≤ g) :
    r + m ≤ K / w ∧ 4 * (r + m) ≤ K ∧
      ∀ j : ℕ, j ≤ r + m →
        (((K - j).factorial : ℝ) / ((2 * g - 2).factorial : ℝ)) ≤
          (g : ℝ) ^ (-(Δ : ℤ) - (j : ℤ)) := by
  let t := r + m
  have ht : 2 ≤ t := by
    dsimp [t]
    omega
  have ht_sq : t ≤ t ^ 2 := by
    calc
      t = t * 1 := by simp
      _ ≤ t * t := Nat.mul_le_mul_left t (by omega)
      _ = t ^ 2 := by rw [pow_two]
  have hgenus_sq : 4 * t ^ 2 ≤ g := by
    change 4 * (n + t ^ 2) ≤ g at hgenus
    omega
  have hΔ : Δ ≤ 2 * t := by
    dsimp [t]
    omega
  have hw_t : w ≤ 2 * t := by
    dsimp [t]
    omega
  have htw_sq : t * w ≤ 2 * t ^ 2 := by
    calc
      t * w ≤ t * (2 * t) := Nat.mul_le_mul_left t hw_t
      _ = 2 * t ^ 2 := by ring
  change t ≤ K / w ∧ 4 * t ≤ K ∧ ∀ j : ℕ, j ≤ t → _
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).2 (by omega), by omega, ?_⟩
  intro j hj
  have hg : 2 ≤ g := by omega
  have hsmall : Δ + j ≤ g - 2 := by omega
  have hindex : 2 * g - 2 - Δ - j = K - j := by omega
  simpa only [hindex, Nat.cast_add, neg_add, sub_eq_add_neg] using
    sublinear_factorial_ratio_component_proved g Δ j hg hsmall

end WP.V5.Task2.CriticalMoving
