import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGridEmpirical

/-! Uniform scales for all tree sizes in the same critical window. Work
with unscaled mesh lengths for the integer levels tested on the spine. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann

variable {m N A j : ℕ}

theorem scale_window (hn : 0 < N) (hm : m ∈ window N) :
    1 / 2 ≤ scale m * N ∧ scale m * N ≤ 2 := by
  have h₀ := scale_pos m
  have h₁ : (N : ℝ) ^ 4 ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
  have h₂ : 2 * (m : ℝ) + 1 < 4 * N ^ 4 := by
    exact_mod_cast (show 2 * m + 1 < 4 * N ^ 4 by
      have h := (Finset.mem_Ico.mp hm).2
      omega)
  have he : (scale m * N) ^ 4 = (9 / 4) * N ^ 4 / (2 * m + 1 : ℝ) := by
    rw [mul_pow, show scale m ^ 4 = (scale m ^ 2) ^ 2 by ring, scale_sq,
      OddBridge.ratio, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have h₃ : (1 / 2 : ℝ) ^ 4 ≤ (scale m * N) ^ 4 := by
    rw [he, le_div_iff₀ (by positivity)]
    linarith
  have h₄ : (scale m * N) ^ 4 ≤ 2 ^ 4 := by
    rw [he, div_le_iff₀ (by positivity)]
    linarith
  exact ⟨le_of_not_gt fun h => h₃.not_gt (pow_lt_pow_left₀ h (by positivity) (by norm_num)),
    le_of_not_gt fun h => h₄.not_gt (pow_lt_pow_left₀ h (by norm_num) (by norm_num))⟩

def gridWidth (A j N : ℕ) : ℝ := (N : ℝ) / (32 * A * 2 ^ j)

theorem gridWidth_pos (ha : 0 < A) (hn : 0 < N) (j : ℕ) : 0 < gridWidth A j N := by
  unfold gridWidth
  positivity

theorem mesh_window (ha : 0 < A) (hn : 0 < N) (hm : m ∈ window N)
    {d : ℝ} (h₀ : (2 * (A : ℝ))⁻¹ ≤ d) (h₁ : d ≤ 2 * A) :
    gridWidth A j N ≤ d / (2 ^ j + 1) / scale m ∧
    d / (2 ^ j + 1) / scale m ≤ 4 * A * N / 2 ^ j := by
  have hs := scale_pos m
  obtain ⟨h₂, h₃⟩ := scale_window hn hm
  have h₄ : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right h₀ (by positivity)) hs.le)
    unfold gridWidth
    field_simp
    nlinarith only [h₃, h₄, mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (2 : ℝ) ^ j by positivity)]
  apply le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₁ (by positivity)) hs.le)
  field_simp
  nlinarith only [h₂, h₄, mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (2 : ℝ) ^ j by positivity)]

theorem ray_window {d a ε : ℝ} (ha : 0 < a) (hε : 100 * ε ≤ a)
    (h₀ : (A : ℝ)⁻¹ ≤ ((2 ^ j + 1 : ℕ) : ℝ) * a)
    (h₁ : ((2 ^ j + 1 : ℕ) : ℝ) * a ≤ A)
    (hd : |d - ((2 ^ j + 1 : ℕ) : ℝ) * a| ≤ ε) :
    (2 * (A : ℝ))⁻¹ ≤ d ∧ d ≤ 2 * A ∧
      a / 2 ≤ d / (2 ^ j + 1) ∧ d / (2 ^ j + 1) ≤ 2 * a := by
  push_cast at h₀ h₁ hd
  have h₃ : 0 ≤ 2 ^ j * a := by positivity
  rw [mul_inv, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  obtain ⟨hd, hd'⟩ := abs_le.mp hd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
