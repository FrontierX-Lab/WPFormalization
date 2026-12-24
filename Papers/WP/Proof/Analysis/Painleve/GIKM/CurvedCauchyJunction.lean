import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyKernel
import Papers.WP.Proof.Analysis.Painleve.GIKM.JunctionCauchyKernel

/-! Quantitative separation of actual curved arms near a transverse junction. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Set

/-- The true curve differs from its tangent by a quadratic error in its own parameter. -/
theorem norm_curve_sub_initial_tangent_le (γ δ : ℝ → ℂ) {s L : ℝ}
    (hs : 0 ≤ s) (hL : 0 ≤ L) (hDeriv : ∀ t ∈ Icc 0 s, HasDerivAt γ (δ t) t)
    (hLip : ∀ t ∈ Icc 0 s, ‖δ t - δ 0‖ ≤ L * t) :
    ‖γ s - γ 0 - (s : ℂ) * δ 0‖ ≤ L * s ^ 2 := by
  let F (t : ℝ) := γ t - t • δ 0
  have hF (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivWithinAt F (δ t - δ 0) (Icc 0 s) t :=
    ((hDeriv t ht).sub (by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (δ 0))).hasDerivWithinAt
  have h := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le hF
    (fun t ht => (hLip t ht).trans (mul_le_mul_of_nonneg_left ht.2 hL))
    ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩
  have hEq : F s - F 0 = γ s - γ 0 - (s : ℂ) * δ 0 := by
    simp only [F, Complex.real_smul, ofReal_zero, zero_mul, sub_zero]
    ring
  rw [hEq, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs] at h
  simpa only [pow_two, mul_assoc] using h

/-- Two curved arms from one junction, each close to its own original tangent,
obey a uniform transverse chord lower bound. -/
theorem norm_curved_arms_difference_ge {v w z₀ z₁ z₂ : ℂ} {s t : ℝ}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : ‖z₁ - z₀ - (s : ℂ) * v‖ ≤ (‖v - w‖ / 4) * s)
    (h₂ : ‖z₂ - z₀ - (t : ℂ) * w‖ ≤ (‖v - w‖ / 4) * t) :
    (‖v - w‖ / 4) * (s + t) ≤ ‖z₁ - z₂‖ := by
  let p := z₁ - z₀ - (s : ℂ) * v
  let q := z₂ - z₀ - (t : ℂ) * w
  have hEq : (s : ℂ) * v - (t : ℂ) * w = (z₁ - z₂) - (p - q) := by
    dsimp [p, q]
    ring
  have hLine := norm_ray_difference_ge_half_angle hv hw hs ht
  rw [hEq] at hLine
  have h := hLine.trans ((norm_sub_le (z₁ - z₂) (p - q)).trans
    (add_le_add le_rfl ((norm_sub_le p q).trans (add_le_add h₁ h₂))))
  linarith

/-- The literal cross-arc Cauchy kernel near a transverse junction is
dominated by the inverse-sum kernel with the explicit angular constant. -/
theorem norm_curved_junction_cauchy_kernel_le {v w z₀ z₁ z₂ d : ℂ} {s t D : ℝ}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : v ≠ w) (hs : 0 < s) (ht : 0 ≤ t)
    (h₁ : ‖z₁ - z₀ - (s : ℂ) * v‖ ≤ (‖v - w‖ / 4) * s)
    (h₂ : ‖z₂ - z₀ - (t : ℂ) * w‖ ≤ (‖v - w‖ / 4) * t)
    (hD : ‖d‖ ≤ D) :
    ‖d / (z₂ - z₁)‖ ≤ (4 * D / ‖v - w‖) / (s + t) := by
  have hAngle : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
  have hSum : 0 < s + t := add_pos_of_pos_of_nonneg hs ht
  have hLower : (‖v - w‖ / 4) * (s + t) ≤ ‖z₂ - z₁‖ := by
    rw [norm_sub_rev z₂ z₁]
    exact norm_curved_arms_difference_ge hv hw hs.le ht h₁ h₂
  have hPos : 0 < (‖v - w‖ / 4) * (s + t) := mul_pos (by positivity) hSum
  rw [norm_div]
  calc
    _ ≤ D / ((‖v - w‖ / 4) * (s + t)) :=
      (div_le_div_of_nonneg_right hD (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left ((norm_nonneg _).trans hD) hPos hLower)
    _ = _ := by field_simp [hAngle.ne', hSum.ne']

end WP.Analysis.PainleveCauchyActual
