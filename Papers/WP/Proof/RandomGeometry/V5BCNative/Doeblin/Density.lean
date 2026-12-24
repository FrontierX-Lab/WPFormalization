import Papers.WP.Proof.RandomGeometry.V5BCNative.Doeblin.Interval

/-! Generic intermediate estimates for the actual transition formula. The final
spine theorem must instantiate every analytic hypothesis by a proved actual
Bessel bound; none is added to its original public type. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.Doeblin
open Set MeasureTheory

theorem transition_density_lower (F H : ℝ → ℝ) {L c C θ b : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hC : 0 < C)
    (hF : ContinuousOn F (Icc 0 L))
    (hlower : ∀ a ∈ Icc (0 : ℝ) L, c ≤ F a)
    (hθ : θ ∈ Ico 0 L) (hb : b ∈ Ico 0 L)
    (hHθ : 0 < H θ) (hHb : 0 ≤ H b)
    (hupper : H θ ≤ C * (L - θ)) :
    (2 * c / (C * L)) * H b * (L - b) ≤
      2 * H b / H θ * ∫ a in Icc (max 0 (θ - b)) (L - b), F a := by
  have hu : 0 < L - θ := by linarith [hθ.2]
  have hv : 0 < L - b := by linarith [hb.2]
  have hmin := product_div_le_min hL hu.le (by linarith [hθ.1]) hv.le
    (by linarith [hb.1])
  have hint := transition_integral_lower F hF hlower hθ hb
  calc
    _ = (2 * H b / (C * (L - θ))) * (c * ((L - θ) * (L - b) / L)) := by
      field_simp [hC.ne', hu.ne', hL.ne']
    _ ≤ (2 * H b / H θ) * (c * min (L - θ) (L - b)) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (by positivity) hHθ hupper
      · exact mul_le_mul_of_nonneg_left hmin hc.le
      · positivity
      · positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (by positivity)

theorem pointwise_minorization (F H : ℝ → ℝ) (L q c C D : ℝ)
    (hL : 0 < L) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (hF : ContinuousOn F (Icc 0 L))
    (hlower : ∀ a ∈ Icc (0 : ℝ) L, c ≤ F a)
    (hH : ∀ θ ∈ Ico (0 : ℝ) L, 0 < H θ)
    (hupper : ∀ θ ∈ Ico (0 : ℝ) L, H θ ≤ C * (L - θ))
    (hderiv : ∀ b ∈ Ico (0 : ℝ) L, |deriv H (L - b)| ≤ D * (L - b)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ θ ∈ Ico (0 : ℝ) L, ∀ b ∈ Ico (0 : ℝ) L,
      ε * (H b * deriv H (L - b) / q) ≤
        2 * H b / H θ * ∫ a in Icc (max 0 (θ - b)) (L - b), F a := by
  let k : ℝ := 2 * c / (C * L)
  let E : ℝ := D * |q|⁻¹ + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  let ε : ℝ := min 1 (k / E)
  have he : 0 < ε := lt_min zero_lt_one (div_pos hk hE)
  have heE : ε * E ≤ k := (le_div_iff₀ hE).mp (min_le_right _ _)
  refine ⟨ε, he, min_le_left _ _, ?_⟩
  intro θ hθ b hb
  have hHb : 0 ≤ H b := (hH b hb).le
  have hv : 0 ≤ L - b := by linarith [hb.2]
  have hw : 0 ≤ H b * (L - b) := mul_nonneg hHb hv
  have hnu : H b * deriv H (L - b) / q ≤ E * H b * (L - b) := by
    calc
      _ ≤ |H b * deriv H (L - b) / q| := le_abs_self _
      _ = H b * |deriv H (L - b)| * |q|⁻¹ := by
        rw [abs_div, abs_mul, abs_of_nonneg hHb, div_eq_mul_inv]
      _ ≤ H b * (D * (L - b)) * |q|⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hderiv b hb) hHb)
          (inv_nonneg.mpr (abs_nonneg q))
      _ ≤ _ := by dsimp [E]; nlinarith [hw]
  calc
    _ ≤ ε * (E * H b * (L - b)) := mul_le_mul_of_nonneg_left hnu he.le
    _ = (ε * E) * (H b * (L - b)) := by ring
    _ ≤ k * (H b * (L - b)) := mul_le_mul_of_nonneg_right heE hw
    _ = k * H b * (L - b) := by ring
    _ ≤ _ := transition_density_lower F H hL hc hC hF hlower hθ hb
      (hH θ hθ) hHb (hupper θ hθ)

end WP.V5.Brownian.Doeblin
