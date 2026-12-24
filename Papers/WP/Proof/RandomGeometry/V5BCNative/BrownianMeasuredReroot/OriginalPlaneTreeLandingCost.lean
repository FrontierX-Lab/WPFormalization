import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLandingReach

/-! The maximum principle propagates a positive lower bound a fixed
multiple of the scale, in either direction. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def crossing : ℝ := (Real.exp 4096000000)⁻¹

theorem crossing_pos : 0 < crossing := inv_pos.mpr (Real.exp_pos _)

theorem transfer_reverse (y : ℤ) (f : ℤ → ℝ) (x : ℤ) :
    transfer y (fun t => f (-t)) x = transfer y f (-x) := by
  rw [transfer, transfer, Visibility.child_sum (fun t => f (-t)) x, Visibility.child_sum]
  rw [show -(x - 1) = -x + 1 by omega, show -(x + 1) = -x - 1 by omega]
  ring

theorem transfer_translate (y : ℤ) (f : ℤ → ℝ) (x d : ℤ) :
    transfer y (fun t => f (t + d)) x = transfer y f (x + d) := by
  rw [transfer, transfer]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  rw [show offspring x i + d = offspring (x + d) i by unfold offspring; omega]

theorem crossing_bound {x y l r : ℤ} {a : ℝ} (hy : 1024 ≤ y) (hspan : r - l ≤ 4000000 * y)
    (f : ℤ → ℝ) (hf : 0 ≤ f l) (ha : 0 ≤ a) (hr : a ≤ f r)
    (hs : ∀ t, l < t → t < r → transfer y f t ≤ f t)
    (hxl : y ≤ x - l) (hxr : x ≤ r) :
    crossing * a ≤ f x := by
  have hy₀ : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hn : 0 ≤ crossing * a := mul_nonneg crossing_pos.le ha
  have he : rise y l r ≤ Real.exp 4096000000 := by
    have h : (r : ℝ) - l ≤ 4000000 * y := by exact_mod_cast hspan
    exact (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr
      ((div_le_iff₀ hy₀).mpr (by linarith)))
  have hl : 1 ≤ rise y l x := by
    have h : (y : ℝ) ≤ x - (l : ℝ) := by exact_mod_cast hxl
    have ht : 1 ≤ 1024 * ((x : ℝ) - l) / y := (le_div_iff₀ hy₀).mpr (by linarith)
    unfold rise
    linarith only [ht, Real.add_one_le_exp (1024 * ((x : ℝ) - l) / y)]
  refine (le_mul_of_one_le_right hn hl).trans ?_
  apply transfer_compare hy (fun t => crossing * a * rise y l t) f _ _ _ (by omega : l ≤ x) hxr
  · rw [rise_left, mul_zero]
    exact hf
  · refine (mul_le_mul_of_nonneg_left he hn).trans ?_
    rw [crossing, mul_right_comm, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    exact hr
  intro t h₁ h₂
  rw [transfer_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (rise_sub hy h₁.le) hn) (hs t h₁ h₂)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
