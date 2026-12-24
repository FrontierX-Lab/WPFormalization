import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveAiryTail
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleExteriorFullL2

/-! The positive Airy segment and matching circle have the same cross kernels up to rotation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle PainleveCauchyActual

/-- The circle's angular tangent divided by the physical separation to the positive segment. -/
def kapaevCirclePositiveTailKernel (a ρ s : ℝ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  (((a * ρ : ℝ) : ℂ) * fourier 1 θ) /
    (kapaevMatchingCircle a (a * ρ) θ - kapaevPositiveAiryTailPoint a ρ s)

/-- The positive segment tangent divided by the physical separation to the circle. -/
def kapaevPositiveTailCircleKernel (a ρ : ℝ) (θ : AddCircle (1 : ℝ)) (s : ℝ) : ℂ :=
  (a : ℂ) /
    (kapaevPositiveAiryTailPoint a ρ s - kapaevMatchingCircle a (a * ρ) θ)

private lemma kapaevMatchingCircleRotation {κ θ : AddCircle (1 : ℝ)} {v : ℂ}
    (hv : fourier 1 κ = v) (a ρ : ℝ) :
    kapaevMatchingCircle a (a * ρ) (κ + θ) + 2 * (a : ℂ) =
      v * (kapaevMatchingCircle a (a * ρ) θ + 2 * (a : ℂ)) := by
  have hF : fourier 1 (κ + θ) = v * fourier 1 θ := by
    rw [← hv, fourier_one, fourier_one, fourier_one, toCircle_add, Circle.coe_mul]
  unfold kapaevMatchingCircle circleCauchyPoint
  rw [hF]
  ring

/-- Rotating the matching circle carries both positive-segment cross kernels to the existing ones. -/
theorem exists_kapaevPositiveTailCircleKernel_rotation :
    ∃ κ : AddCircle (1 : ℝ), ∀ a ρ s (θ : AddCircle (1 : ℝ)),
      kapaevCirclePositiveTailKernel a ρ s θ = kapaevCircleExteriorKernel a 1 ρ s (κ + θ) ∧
        kapaevPositiveTailCircleKernel a ρ θ s = kapaevExteriorCircleKernel a 1 ρ (κ + θ) s := by
  obtain ⟨κ, hκ, _⟩ := exists_kapaev_airyleft_matching_circle_angular_junction
    (by norm_num : (1 : ℝ) ^ 2 = 1)
  refine ⟨κ, ?_⟩
  intro a ρ s θ
  let v := kapaevAiryLeftHalfDirection 1 ^ 2
  have hv : ‖v‖ = 1 := norm_kapaevAiryLeftRay_tangent (by norm_num)
  have hv₀ : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv
  have hF : fourier 1 (κ + θ) = v * fourier 1 θ := by
    change fourier 1 κ = v at hκ
    rw [← hκ, fourier_one, fourier_one, fourier_one, toCircle_add, Circle.coe_mul]
  have hRay : kapaevAiryScaledLeftRay a 1 (ρ + s) + 2 * (a : ℂ) =
      v * (kapaevPositiveAiryTailPoint a ρ s + 2 * (a : ℂ)) := by
    rw [kapaevAiryScaledLeftRay, kapaevPositiveAiryTailPoint_eq]
    dsimp only [v]
    push_cast
    ring
  have hCircle := kapaevMatchingCircleRotation hκ (θ := θ) a ρ
  have hDifference :
      kapaevAiryScaledLeftRay a 1 (ρ + s) - kapaevMatchingCircle a (a * ρ) (κ + θ) =
        v * (kapaevPositiveAiryTailPoint a ρ s - kapaevMatchingCircle a (a * ρ) θ) := by
    linear_combination hRay - hCircle
  have hDifference' :
      kapaevMatchingCircle a (a * ρ) (κ + θ) - kapaevAiryScaledLeftRay a 1 (ρ + s) =
        v * (kapaevMatchingCircle a (a * ρ) θ - kapaevPositiveAiryTailPoint a ρ s) := by
    linear_combination -hDifference
  constructor
  · rw [kapaevCircleExteriorKernel, hF, hDifference', kapaevCirclePositiveTailKernel,
      show ((a * ρ : ℝ) : ℂ) * (v * fourier 1 θ) = v * (((a * ρ : ℝ) : ℂ) * fourier 1 θ) by ring,
      mul_div_mul_left _ _ hv₀]
  · rw [kapaevExteriorCircleKernel, hDifference, kapaevPositiveTailCircleKernel,
      show (a : ℂ) * kapaevAiryLeftHalfDirection 1 ^ 2 = v * (a : ℂ) by exact mul_comm _ _,
      mul_div_mul_left _ _ hv₀]

/-- The strict angular separation from either outward left ray controls the cross denominator. -/
theorem kapaevPositiveTail_leftRay_distance {a ε ρ s t : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hs : 0 ≤ ρ + s) (ht : 0 ≤ ρ + t) :
    a * (‖(1 : ℂ) - kapaevAiryLeftHalfDirection ε ^ 2‖ / 2) * ((ρ + s) + (ρ + t)) ≤
      ‖kapaevPositiveAiryTailPoint a ρ s - kapaevAiryScaledLeftRay a ε (ρ + t)‖ := by
  let v := kapaevAiryLeftHalfDirection ε ^ 2
  have hv : ‖v‖ = 1 := norm_kapaevAiryLeftRay_tangent hε
  have hD := norm_ray_difference_ge_half_angle (v := (1 : ℂ)) (w := v) (by simp) hv hs ht
  have hEq : kapaevPositiveAiryTailPoint a ρ s - kapaevAiryScaledLeftRay a ε (ρ + t) =
      (a : ℂ) * ((((ρ + s : ℝ) : ℂ)) * 1 - ((ρ + t : ℝ) : ℂ) * v) := by
    rw [kapaevPositiveAiryTailPoint_eq, kapaevAiryScaledLeftRay]
    dsimp only [v]
    push_cast
    ring
  rw [hEq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha]
  simpa only [v, mul_assoc] using mul_le_mul_of_nonneg_left hD ha.le

end WP.Analysis.PainleveKapaevSaddleActual
