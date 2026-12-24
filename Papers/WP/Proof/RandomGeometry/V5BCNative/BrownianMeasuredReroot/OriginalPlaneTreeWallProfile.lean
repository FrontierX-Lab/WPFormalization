import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallPrinciple

/-! A quartic test function vanishing at the ends of the plateau. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def profile (h x : ℤ) : ℝ :=
  ((h : ℝ) ^ 2 - ((x : ℝ) - 4 * h) ^ 2) ^ 2 / (h : ℝ) ^ 4

theorem profile_nonneg (h x : ℤ) : 0 ≤ profile h x := by
  unfold profile
  positivity

theorem profile_le {h x : ℤ} (hh : 1024 ≤ h) (hx : 3 * h ≤ x) (hx' : x ≤ 5 * h) :
    profile h x ≤ 1 := by
  have hl : 3 * (h : ℝ) ≤ x := by exact_mod_cast hx
  have hr : (x : ℝ) ≤ 5 * h := by exact_mod_cast hx'
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  refine (div_le_one (by positivity : (0 : ℝ) < (h : ℝ)^4)).mpr ?_
  rw [show (h : ℝ)^4 = ((h : ℝ)^2)^2 by ring]
  have ht : 0 ≤ (h : ℝ)^2 - ((x : ℝ) - 4 * h)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  exact pow_le_pow_left₀ ht (sub_le_self _ (sq_nonneg _)) _

theorem profile_left (h : ℤ) : profile h (3 * h) = 0 := by
  unfold profile
  push_cast
  ring_nf

theorem profile_right (h : ℤ) : profile h (5 * h) = 0 := by
  unfold profile
  push_cast
  ring_nf

theorem profile_mid {h : ℤ} (hh : 1024 ≤ h) : profile h (4 * h) = 1 := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  unfold profile
  push_cast
  field_simp
  ring

theorem profile_step {h : ℤ} (hh : 1024 ≤ h) (x : ℤ) :
    (3 - 8 / (h : ℝ)^2) * profile h x ≤ ∑ i, profile h (offspring x i) := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  rw [Visibility.child_sum]
  unfold profile
  push_cast
  field_simp
  linarith only [sq_nonneg (2 * (h : ℝ)^2 - ((x : ℝ) - 4 * h)^2),
    sq_nonneg (((x : ℝ) - 4 * h)^2), sq_nonneg (h : ℝ)]

def chance : ℝ := 1 / 10^12

theorem chance_pos : 0 < chance := by norm_num [chance]

theorem profile_discount {h : ℤ} (hh : 1024 ≤ h) :
    12 * chance ≤ (keep h ^ 2 * chance + keep h * rate h) * (3 - 8 / (h : ℝ)^2) := by
  have h₀ : (1024 : ℝ) ≤ h := by exact_mod_cast hh
  have h₁ : (0 : ℝ) < h := by linarith
  have hd : 2 ≤ 3 - 8 / (h : ℝ)^2 := by
    have : 8 / (h : ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have ha := mul_le_mul_of_nonneg_right (keep_sq hh).1 (by linarith : 0 ≤ 3 - 8 / (h : ℝ)^2)
  have hb := mul_le_mul (keep_bounds hh).1 hd (by norm_num) (by linarith [(keep_bounds hh).1])
  have hc := mul_le_mul_of_nonneg_left hb (by unfold rate; positivity : 0 ≤ rate h)
  simp only [chance, rate, div_eq_mul_inv, mul_inv_rev] at ha hc ⊢
  linarith only [ha, hc, sq_nonneg (((h : ℝ)^2)⁻¹), inv_nonneg.mpr (sq_nonneg (h : ℝ))]

theorem profile_sub {h : ℤ} (hh : 1024 ≤ h) (x : ℤ) :
    chance * profile h x ≤ transfer h (fun y => chance * profile h y) x +
      keep h * (∑ i, profile h (offspring x i)) * rate h / 12 := by
  have h₁ := mul_le_mul_of_nonneg_right (profile_discount hh) (profile_nonneg h x)
  have hk := zero_le_one.trans (keep_bounds hh).1
  have h₂ := mul_le_mul_of_nonneg_left (profile_step hh x)
    (by have := chance_pos; unfold rate; positivity : 0 ≤ keep h ^ 2 * chance + keep h * rate h)
  rw [transfer_mul, transfer]
  linarith only [h₁, h₂]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
