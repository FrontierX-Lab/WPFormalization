import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepShift

/-! A uniform estimate on the change of the correction term, including
the step towards level zero. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {x y g : ℤ}

theorem steep_anti (hx : 0 ≤ x) (h : x ≤ y) : steep y ≤ steep x := by
  have h₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ : (x : ℝ) ≤ y := by exact_mod_cast h
  have ht : spineFactor (1 / 16) y ≤ spineFactor (1 / 16) x :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  exact div_le_div₀ (factor_pos hx).le ht (by positivity) (by gcongr)

theorem slope_up (hx : 0 ≤ x) : slope (x + 1) ≤ slope x := by
  have h₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  unfold slope
  refine div_le_div₀ (steep_pos hx).le (steep_anti hx (by omega)) (by positivity) ?_
  push_cast
  gcongr
  linarith

theorem slope_down (hx : 10 ^ 15 ≤ x) :
    slope (x - 1) ≤ (1 + 1 / 10 ^ 12) * slope x := by
  have h₀ : (10 : ℝ) ^ 15 ≤ x := by exact_mod_cast hx
  have h₁ : (0 : ℝ) < x := by linarith
  have h₂ : 0 < x := by omega
  have h₃ : 1 / (x : ℝ) ≤ 1 / 10 ^ 15 := one_div_le_one_div_of_le (by norm_num) h₀
  have h₄ : (1 + 1 / (x : ℝ)) ^ 4 ≤ 1 + 1 / 10 ^ 12 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_right h₃ 1) 4).trans (by norm_num)
  have ht : steep (x - 1) ≤ (1 + 1 / (x : ℝ)) ^ 2 * steep x := by
    refine (steep_down h₂).trans ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right ?_ _) (by positivity)) (steep_pos h₂.le).le
    exact div_le_self (by positivity) (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₄ (slope_nonneg h₂.le))
  unfold slope
  push_cast
  rw [sub_add_cancel]
  exact (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq (by field_simp)

def potential (x g : ℤ) : ℝ := steep x + cushion g * slope x

theorem steep_le_potential (hx : 0 ≤ x) (hg : 0 ≤ g) : steep x ≤ potential x g :=
  le_add_of_nonneg_right (mul_nonneg (cushion_nonneg hg) (slope_nonneg hx))

theorem potential_sum (hx : 10 ^ 15 ≤ x) (hg : 0 ≤ g) :
    potential (x - 1) (max 0 (g - 1)) + potential x g + potential (x + 1) (g + 1) ≤
      3 * potential x g + (3 + 1 / 8 +
        (cushion (max 0 (g - 1)) + cushion (g + 1) - 2 * cushion g)) * slope x := by
  let a := max 0 (g - 1)
  have ha : 0 ≤ a := le_max_left _ _
  have hb := mul_le_mul_of_nonneg_left (slope_down hx) (cushion_nonneg ha)
  have hc := mul_le_mul_of_nonneg_left (slope_up (show 0 ≤ x by omega))
    (cushion_nonneg (show 0 ≤ g + 1 by omega))
  have hd := mul_le_mul_of_nonneg_right (cushion_le ha) (slope_nonneg (show 0 ≤ x by omega))
  unfold potential
  unfold a at hb hd
  linarith only [hb, hc, hd, steep_sum (show 100 ≤ x by omega), slope_nonneg (show 0 ≤ x by omega)]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
