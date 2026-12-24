import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepGap
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReachBarrier

/-! The power is strictly greater than one. A smaller power from
the first passage estimate is divided by the height plus one. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open private Boltzmann.ratio from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineFirst

def steep (x : ℤ) : ℝ := spineFactor (1 / 16) x / (x + 1 : ℝ)

def slope (x : ℤ) : ℝ := steep x / ((x : ℝ) + 1) ^ 2

variable {x : ℤ}

theorem steep_pos (hx : 0 ≤ x) : 0 < steep x :=
  div_pos (factor_pos hx) (by have : (0 : ℝ) ≤ x := by exact_mod_cast hx
                              positivity)

theorem slope_nonneg (hx : 0 ≤ x) : 0 ≤ slope x :=
  div_nonneg (steep_pos hx).le (sq_nonneg _)

theorem steep_down (hx : 0 < x) :
    steep (x - 1) ≤ (1 + 1 / (x : ℝ)) * (1 + 1 / x / 16) * steep x := by
  have h : (0 : ℝ) < x := by exact_mod_cast hx
  have h₁ := Boltzmann.ratio (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    (by norm_num) hx.le (show 0 ≤ x - 1 by omega)
  push_cast at h₁
  rw [sub_add_cancel, show ((x : ℝ) + 1) / x - 1 = 1 / x by field_simp; ring] at h₁
  unfold steep
  push_cast
  rw [sub_add_cancel]
  exact (div_le_div_of_nonneg_right h₁ h.le).trans_eq (by field_simp)

theorem steep_up (hx : 0 < x) :
    steep (x + 1) ≤ (1 - 1 / ((x : ℝ) + 2)) * (1 - 1 / (x + 2) / 16) * steep x := by
  have h : (0 : ℝ) < x := by exact_mod_cast hx
  have h₂ := Boltzmann.ratio (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    (by norm_num) hx.le (show 0 ≤ x + 1 by omega)
  push_cast at h₂
  rw [show ((x : ℝ) + 1) / (x + 1 + 1) - 1 = -(1 / (x + 2)) by field_simp; ring] at h₂
  unfold steep
  push_cast
  rw [show (x : ℝ) + 1 + 1 = x + 2 by ring]
  exact (div_le_div_of_nonneg_right h₂ (by positivity)).trans_eq (by field_simp; ring)

private theorem steep_scalar {y : ℝ} (hy : 100 ≤ y) :
    (1 + 1 / y) * (1 + 1 / y / 16) + (1 - 1 / (y + 2)) * (1 - 1 / (y + 2) / 16) ≤
      2 + 3 / (y + 1) ^ 2 := by
  have hp : 0 < y := by linarith
  field_simp
  obtain ⟨d, hd, rfl⟩ : ∃ d : ℝ, 0 ≤ d ∧ y = 100 + d :=
    ⟨y - 100, sub_nonneg.mpr hy, by ring⟩
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem steep_sum (hx : 100 ≤ x) :
    steep (x - 1) + steep x + steep (x + 1) ≤ 3 * steep x + 3 * slope x := by
  have hp : 0 < x := by omega
  have hh := mul_le_mul_of_nonneg_right (steep_scalar (show (100 : ℝ) ≤ x by exact_mod_cast hx))
    (steep_pos hp.le).le
  unfold slope
  have h₁ := steep_down hp
  have h₂ := steep_up hp
  simp only [div_eq_mul_inv] at h₁ h₂ hh ⊢
  linarith only [hh, h₁, h₂]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
