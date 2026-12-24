import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleCount

/-! Exact potential of a lazy simple walk killed at the endpoints 0 and H.
It controls the first moment of the number of visible vertices. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility

def cap (R : ℤ) : ℝ := 3 * R * (R + 1)

def gap (R x : ℤ) : ℝ := if x ≤ R then (R - x : ℝ) * (R - x + 1) else 0

def green (H R x : ℤ) : ℝ := cap R * (1 - (x : ℝ) / H) - 3 * gap R x

def source (R x : ℤ) : ℝ := if x ≤ R then 1 else 0

def spread (R : ℤ) : ℝ := 3 + 2 * cap R ^ 2

def upper (H R x : ℤ) : ℝ := spread R * (x : ℝ) * (H - x)

theorem green_bounds {x H R : ℤ} (hr : 0 < R) (hrh : R < H) (hx : 0 ≤ x) (hx' : x ≤ H) :
    0 ≤ green H R x ∧ green H R x ≤ cap R := by
  have hR : (0 : ℝ) < R := by exact_mod_cast hr
  have hRH : (R : ℝ) < H := by exact_mod_cast hrh
  have hH := hR.trans hRH
  have hX : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hXH : (x : ℝ) ≤ H := by exact_mod_cast hx'
  have hc : 0 ≤ cap R := by unfold cap; positivity
  have hg : 0 ≤ gap R x := by
    unfold gap
    split
    · next h =>
      have : (0 : ℝ) ≤ R - x := sub_nonneg.mpr (by exact_mod_cast h)
      positivity
    · exact le_rfl
  refine ⟨?_, sub_le_self _ (by positivity) |>.trans
    (mul_le_of_le_one_right hc (sub_le_self _ (div_nonneg hX hH.le)))⟩
  by_cases h : x ≤ R
  · have hxr : (x : ℝ) ≤ R := by exact_mod_cast h
    have h₁ : (R : ℝ) * (R + 1) / H ≤ R + 1 := by
      rw [div_le_iff₀ hH]
      nlinarith
    have h₂ : 0 ≤ (x : ℝ) * (2 * R + 1 - x - R * (R + 1) / (H : ℝ)) :=
      mul_nonneg hX (by linarith only [hxr, h₁])
    rw [green, gap, ite_eq_left h, cap]
    simp only [div_eq_mul_inv] at h₂ ⊢
    linarith only [h₂]
  · rw [green, gap, ite_eq_right h, mul_zero, sub_zero]
    exact mul_nonneg hc (sub_nonneg.mpr ((div_le_one hH).mpr hXH))

theorem green_large {x H R : ℤ} (hr : 0 < R) (hx : R < x) (hh : 2 * x ≤ H) :
    (R : ℝ) ^ 2 ≤ green H R x := by
  have hR : (0 : ℝ) < R := by exact_mod_cast hr
  have hH : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hX : 2 * (x : ℝ) ≤ H := by exact_mod_cast hh
  have h : (1 : ℝ) / 2 ≤ 1 - x / (H : ℝ) := by
    have : (x : ℝ) / H ≤ 1 / 2 := (div_le_iff₀ hH).mpr (by linarith)
    linarith
  rw [green, gap, ite_eq_right (not_le.mpr hx), mul_zero, sub_zero, cap]
  exact le_trans (b := 3 * (R : ℝ) * (R + 1) * (1 / 2)) (by nlinarith)
    (mul_le_mul_of_nonneg_left h (by positivity))

theorem upper_nonneg {x H : ℤ} (R : ℤ) (hx : 0 ≤ x) (hx' : x ≤ H) : 0 ≤ upper H R x := by
  have : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have : (0 : ℝ) ≤ H - x := sub_nonneg.mpr (by exact_mod_cast hx')
  unfold upper spread
  positivity

theorem child_sum (f : ℤ → ℝ) (x : ℤ) :
    ∑ i : Fin 3, f (offspring x i) = f (x - 1) + f x + f (x + 1) := by
  rw [Fin.sum_univ_three]
  simp only [offspring, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show x + (↑(2 : ℕ) : ℤ) - 1 = x + 1 by omega]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, add_sub_cancel_right]

theorem green_equation (H R x : ℤ) :
    source R x + ((∑ i : Fin 3, green H R (offspring x i)) * 2 + 6 * green H R x) / 12 =
      green H R x := by
  rw [child_sum]
  rcases lt_trichotomy x R with h | rfl | h
  · simp only [green, gap, source, ite_eq_left h.le, ite_eq_left (show x - 1 ≤ R by omega),
      ite_eq_left (show x + 1 ≤ R by omega)]
    push_cast
    ring
  · simp only [green, gap, source, ite_eq_left (le_refl x),
      ite_eq_left (show x - 1 ≤ x by omega), ite_eq_right (show ¬x + 1 ≤ x by omega)]
    push_cast
    ring
  · rcases eq_or_lt_of_le (show R + 1 ≤ x by omega) with he | h'
    · subst x
      simp only [green, gap, source, ite_eq_right (show ¬R + 1 ≤ R by omega),
        ite_eq_right (show ¬R + 1 + 1 ≤ R by omega),
        ite_eq_left (show R + 1 - 1 ≤ R by omega)]
      push_cast
      ring
    · simp only [green, gap, source, ite_eq_right (show ¬x ≤ R by omega),
        ite_eq_right (show ¬x + 1 ≤ R by omega), ite_eq_right (show ¬x - 1 ≤ R by omega)]
      push_cast
      ring

theorem upper_equation (H R x : ℤ) :
    1 + ((∑ i : Fin 3, upper H R (offspring x i)) * 2 + 6 * upper H R x +
      6 * cap R ^ 2) / 12 ≤ upper H R x := by
  rw [child_sum]
  unfold upper spread
  push_cast
  linarith only [sq_nonneg (cap R)]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Visibility
