import Mathlib

/-! Truncation at any sufficiently small fixed multiple of the genus in Theorem 1.1. -/

noncomputable section
set_option autoImplicit false
namespace WP.HigherOrder

/-- The threshold and the prefactor are uniform in the multiplier.
The rate is positive for each fixed positive multiplier. -/
theorem small_linear_floor (C B c : ℝ) (hC : 0 < C) (hB : 0 < B) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ g : ℕ, N ≤ g →
        let K := ⌊t * g⌋₊
        (K : ℝ) ≤ c * (2 * g - 1) ∧
        C * B ^ (K + 1) * ((K + 1).factorial : ℝ) / (2 * (g : ℝ) - 1) ^ (K + 1) ≤
          C * Real.exp (-(Real.log 2 * t) * g) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (4 * B))
  refine ⟨min c (1 / (4 * B)),by positivity,N,?_⟩
  intro t ht ht' g hg K
  have hg₁ : (1 : ℝ) ≤ g :=
    (le_max_left _ _).trans (hN.le.trans (Nat.cast_le.mpr hg))
  have hg₂ : 4 * B ≤ (g : ℝ) :=
    (le_max_right _ _).trans (hN.le.trans (Nat.cast_le.mpr hg))
  have hk : (K : ℝ) ≤ t * g := Nat.floor_le (by positivity)
  have hh : (g : ℝ) ≤ 2 * g - 1 := by linarith
  refine ⟨hk.trans (mul_le_mul (ht'.trans (min_le_left _ _)) hh (by positivity) hc.le),?_⟩
  let L := K + 1
  have hl : (L : ℝ) = K + (1 : ℝ) := by simp [L]
  have hx : t * (4 * B) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (ht'.trans (min_le_right _ _))
  have hr : B * (L : ℝ) / (2 * (g : ℝ) - 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    rw [hl]
    linarith only [hh,hg₂,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg g),
      mul_le_mul_of_nonneg_left hk hB.le]
  have hfact : (L.factorial : ℝ) ≤ (L : ℝ) ^ L := by exact_mod_cast Nat.factorial_le_pow L
  have hh₀ : 0 < 2 * (g : ℝ) - 1 := by linarith
  calc
    _ ≤ C * B ^ L * (L : ℝ) ^ L / (2 * (g : ℝ) - 1) ^ L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfact (by positivity)) (by positivity)
    _ = C * (B * L / (2 * (g : ℝ) - 1)) ^ L := by rw [div_pow,mul_pow]; ring
    _ ≤ C * (1 / 2 : ℝ) ^ L :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr L) hC.le
    _ = C * Real.exp ((L : ℝ) * -Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2),one_div]
    _ ≤ C * Real.exp (-(Real.log 2 * t) * g) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      have htL : t * (g : ℝ) ≤ L := by rw [hl]; exact (Nat.lt_floor_add_one _).le
      linarith only [mul_le_mul_of_nonneg_left htL (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

end WP.HigherOrder
