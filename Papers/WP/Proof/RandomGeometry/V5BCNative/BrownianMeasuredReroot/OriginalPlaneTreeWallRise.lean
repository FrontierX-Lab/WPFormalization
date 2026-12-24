import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallPlateau

/-! A lower bound for reaching the plateau without ever dropping below
the entrance level. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def rise (h b x : ℤ) : ℝ :=
  Real.exp (1024 * ((x : ℝ) - b) / h) - 1

private theorem exp_pair {u : ℝ} (hu : 0 ≤ u) :
    2 + u ^ 2 ≤ Real.exp (2 * u) + Real.exp (-(2 * u)) := by
  have ha := Real.add_one_le_exp u
  have hb : Real.exp (-u) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hc := pow_le_pow_left₀ hu (by linarith : u ≤ Real.exp u - Real.exp (-u)) 2
  have hd : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [two_mul, neg_add, Real.exp_add, Real.exp_add]
  linarith only [hc, hd]

private theorem rise_step {h : ℤ} (hh : 1024 ≤ h) (b x : ℤ) :
    (3 + 262144 / (h : ℝ)^2) * rise h b x ≤ ∑ i, rise h b (offspring x i) := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hp := exp_pair (u := 512 / (h : ℝ)) (by positivity)
  rw [div_pow, show (512 : ℝ)^2 = 262144 by norm_num] at hp
  have hs := mul_le_mul_of_nonneg_left hp
    (Real.exp_pos (1024 * ((x : ℝ) - b) / h)).le
  rw [Visibility.child_sum]
  unfold rise
  push_cast
  rw [show 1024 * ((x : ℝ) - 1 - b) / h =
    1024 * ((x : ℝ) - b) / h + -(2 * (512 / h)) by ring,
    show 1024 * ((x : ℝ) + 1 - b) / h =
    1024 * ((x : ℝ) - b) / h + 2 * (512 / h) by ring, Real.exp_add, Real.exp_add]
  linarith only [hs, (by positivity : (0 : ℝ) ≤ 262144 / (h : ℝ)^2)]

theorem rise_sub {h : ℤ} (hh : 1024 ≤ h) {b x : ℤ} (hx : b ≤ x) :
    rise h b x ≤ transfer h (rise h b) x := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hk := (keep_bounds hh).1
  have ha : 1 ≤ keep h^2 := by nlinarith only [hk]
  have hb := mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 262144 / (h : ℝ)^2)
  have hd : 12 ≤ keep h ^ 2 * (3 + 262144 / (h : ℝ)^2) := by
    have hc := (keep_sq hh).1
    simp only [div_eq_mul_inv] at hb hc ⊢
    linarith only [hb, hc, inv_nonneg.mpr (sq_nonneg (h : ℝ))]
  have h₁ : 0 ≤ rise h b x := by
    have : (0 : ℝ) ≤ x - (b : ℝ) := sub_nonneg.mpr (by exact_mod_cast hx)
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hd h₁
  have h₃ := mul_le_mul_of_nonneg_left (rise_step hh b x) (sq_nonneg (keep h))
  unfold transfer
  linarith only [h₂, h₃]

theorem rise_left (h b : ℤ) : rise h b b = 0 := by simp [rise]

theorem rise_right {h b : ℤ} (hh : 1024 ≤ h) (hb : -h ≤ b) :
    rise h b (4 * h) ≤ Real.exp 5120 := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have h₁ : -(h : ℝ) ≤ b := by exact_mod_cast hb
  refine (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr ?_)
  push_cast
  exact (div_le_iff₀ h₀).mpr (by linarith)

theorem rise_root {h b : ℤ} (hh : 1024 ≤ h) (hb : h ≤ -64 * b) :
    1 ≤ rise h b 0 := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have h₁ : (h : ℝ) ≤ -64 * b := by exact_mod_cast hb
  have hu : 1 ≤ 1024 * ((0 : ℝ) - b) / h := (le_div_iff₀ h₀).mpr (by linarith)
  unfold rise
  push_cast
  linarith only [hu, Real.add_one_le_exp (1024 * ((0 : ℝ) - b) / h)]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
