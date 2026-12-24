import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepTrapBound

/-! The gap is the current altitude less its running minimum. It is
reflected at zero. This compactly supported correction has large negative
second difference in the strip where a deep obstruction is unavailable. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def cushion (g : ℤ) : ℝ :=
  (if g < 131072 then (131072 - (g : ℝ)) ^ 2 / 8 else 0) -
    if g < 4096 then 3 * (4096 - (g : ℝ)) ^ 2 else 0

variable {g : ℤ}

theorem cushion_nonneg (hg : 0 ≤ g) : 0 ≤ cushion g := by
  unfold cushion
  by_cases h : g < 4096
  · rw [ite_eq_left h, ite_eq_left (show g < 131072 by omega)]
    have hh : (g : ℝ) < 4096 := by exact_mod_cast h
    have hg₀ : (0 : ℝ) ≤ g := by exact_mod_cast hg
    have h₀ : 5 * (4096 - (g : ℝ)) ≤ 131072 - g := by linarith
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 5 * (4096 - (g : ℝ)) by linarith) h₀ 2
    nlinarith [sq_nonneg (4096 - (g : ℝ))]
  rw [ite_eq_right h, sub_zero]
  split <;> positivity

theorem cushion_le (hg : 0 ≤ g) : cushion g ≤ 10 ^ 10 := by
  unfold cushion
  refine le_trans (sub_le_self _ (by split <;> positivity)) ?_
  split
  · rename_i h
    have h₀ : (g : ℝ) < 131072 := by exact_mod_cast h
    have h₁ : (0 : ℝ) ≤ g := by exact_mod_cast hg
    have hh := pow_le_pow_left₀ (show 0 ≤ 131072 - (g : ℝ) by linarith)
      (show 131072 - (g : ℝ) ≤ 131072 by linarith) 2
    linarith only [hh]
  norm_num

theorem cushion_small (hg : 0 ≤ g) (h : g < 4096) :
    cushion (max 0 (g - 1)) + cushion (g + 1) ≤ 2 * cushion g - 4 := by
  rcases hg.eq_or_lt with rfl | hg
  · norm_num [cushion]
  rw [max_eq_right (by omega)]
  rcases (show g ≤ 4095 by omega).eq_or_lt with rfl | h'
  · norm_num [cushion]
  simp only [cushion, ite_eq_left (show g - 1 < 131072 by omega),
    ite_eq_left (show g < 131072 by omega), ite_eq_left (show g + 1 < 131072 by omega),
    ite_eq_left (show g - 1 < 4096 by omega), ite_eq_left (show g + 1 < 4096 by omega),
    ite_eq_left h]
  push_cast
  linarith

theorem cushion_large (h : 4096 ≤ g) :
    cushion (max 0 (g - 1)) + cushion (g + 1) ≤ 2 * cushion g + 1 / 4 := by
  rw [max_eq_right (by omega)]
  rcases h.eq_or_lt with rfl | h
  · norm_num [cushion]
  rcases lt_trichotomy g 131072 with h' | rfl | h'
  · rcases (show g ≤ 131071 by omega).eq_or_lt with rfl | h''
    · norm_num [cushion]
    simp only [cushion, ite_eq_left (show g - 1 < 131072 by omega),
      ite_eq_left (show g + 1 < 131072 by omega), ite_eq_left h',
      ite_eq_right (show ¬g - 1 < 4096 by omega), ite_eq_right (show ¬g < 4096 by omega),
      ite_eq_right (show ¬g + 1 < 4096 by omega)]
    push_cast
    linarith
  · norm_num [cushion]
  simp only [cushion, ite_eq_right (show ¬g - 1 < 131072 by omega),
    ite_eq_right (show ¬g + 1 < 131072 by omega), ite_eq_right (show ¬g < 131072 by omega),
    ite_eq_right (show ¬g - 1 < 4096 by omega), ite_eq_right (show ¬g < 4096 by omega),
    ite_eq_right (show ¬g + 1 < 4096 by omega)]
  norm_num

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
