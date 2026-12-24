import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleSpectralSeparation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalExteriorJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleSaddleCrossKernels

/-! Uniform spectral separation for the matching circle and exterior rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter Set PainleveCauchyActual PainleveSpectralConeActual

private lemma norm_spectralUnit (θ : ℝ) : ‖exp (I * (θ : ℂ))‖ = 1 := by
  simp [norm_exp, mul_re]

/-- A ray with a different direction is proportionally separated from the entire left contour ray. -/
theorem exists_kapaevExteriorRay_spectralRay_distance {a ε ρ θ : ℝ} (ha : 0 < a)
    (he : ε ^ 2 = 1) (hρ : 0 ≤ ρ)
    (hθ : kapaevAiryLeftHalfDirection ε ^ 2 ≠ exp (I * (θ : ℂ))) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ r : ℝ in atTop, ∀ s ≥ 0,
      d * r ≤ ‖kapaevAiryScaledLeftRay a ε (ρ + s) - spectralConeRay r θ‖ := by
  let v := kapaevAiryLeftHalfDirection ε ^ 2
  let u := exp (I * (θ : ℂ))
  let d := ‖v - u‖ / 4
  have hd : 0 < d := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hθ)) (by norm_num)
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (2 * a / d)]
    with r hr hLarge
  intro s hs
  have hR := norm_ray_difference_ge_half_angle (norm_kapaevAiryLeftRay_tangent he)
    (norm_spectralUnit θ) (mul_nonneg ha.le (add_nonneg hρ hs)) hr
  let z := kapaevAiryScaledLeftRay a ε (ρ + s) - spectralConeRay r θ
  have hD : ((a * (ρ + s) : ℝ) : ℂ) * v - (r : ℂ) * u = z + 2 * (a : ℂ) := by
    unfold z v u kapaevAiryScaledLeftRay spectralConeRay
    push_cast
    ring
  change ‖v - u‖ / 2 * (a * (ρ + s) + r) ≤
    ‖((a * (ρ + s) : ℝ) : ℂ) * v - (r : ℂ) * u‖ at hR
  rw [hD] at hR
  have hN := norm_add_le z (2 * (a : ℂ))
  rw [norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos ha] at hN
  have hL := (div_le_iff₀ hd).mp hLarge
  have hP := mul_nonneg (norm_nonneg (v - u)) (mul_nonneg ha.le (add_nonneg hρ hs))
  change d * r ≤ ‖z‖
  dsimp only [d] at *
  nlinarith only [hR, hN, hL, hP]

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- A matching circle is bounded uniformly in the original angular coordinate. -/
theorem eventually_kapaevMatchingCircle_spectralRay_distance {a ρ θ : ℝ}
    (ha : 0 < a) (hρ : 0 ≤ ρ) :
    ∀ᶠ r : ℝ in atTop, ∀ φ : AddCircle (1 : ℝ),
      (1 / 2 : ℝ) * r ≤ ‖kapaevMatchingCircle a (a * ρ) φ - spectralConeRay r θ‖ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (2 * (a * ρ + 2 * a))]
    with r hr hLarge
  intro φ
  have hCircle : ‖kapaevMatchingCircle a (a * ρ) φ‖ ≤ a * ρ + 2 * a := by
    unfold kapaevMatchingCircle circleCauchyPoint
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_neg, norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_ofNat]
    simp only [norm_real, Real.norm_eq_abs, abs_of_pos ha, abs_of_nonneg (mul_nonneg ha.le hρ), add_comm,
      le_refl]
  have hN : ‖spectralConeRay r θ‖ = r := by
    unfold spectralConeRay
    rw [norm_mul, norm_spectralUnit, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hB := norm_sub_norm_le (spectralConeRay r θ) (kapaevMatchingCircle a (a * ρ) φ)
  rw [hN, norm_sub_rev] at hB
  linarith only [hCircle, hB, hLarge]

end WP.Analysis.PainleveKapaevSaddleActual
