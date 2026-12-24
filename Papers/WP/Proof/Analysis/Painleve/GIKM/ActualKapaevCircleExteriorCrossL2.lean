import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleExteriorJunction

/-! The two cross integrals at an actual exterior-ray and matching-circle junction. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle MeasureTheory Set PainleveCauchyActual
open scoped ENNReal

private lemma measurable_matchingCircle (a R : ℝ) : Measurable (kapaevMatchingCircle a R) := by
  unfold kapaevMatchingCircle circleCauchyPoint
  exact (continuous_const.add
    ((map_continuous (fourier (T := (1 : ℝ)) 1)).const_mul (R : ℂ))).measurable

private lemma measurable_scaledLeftRay (a ε : ℝ) : Measurable (kapaevAiryScaledLeftRay a ε) := by
  unfold kapaevAiryScaledLeftRay
  fun_prop

set_option maxHeartbeats 650000 in
-- The literal integrals elaborate through two restricted measures.
/-- The actual matching circle, integrated over either angular half, sends an L² density
into the full corresponding exterior-ray half-line with a uniform square bound. -/
theorem kapaev_circle_half_to_exterior_lintegral_square {a ε ρ σ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (hσ : |σ| = 1) {f : ℝ → ℂ} (hf : Measurable f) :
    let θ := kapaevExteriorJunctionHalfAngle hε σ
    let C := kapaevMatchingCircle a (a * ρ) ∘ θ
    let Q := fun s => kapaevAiryScaledLeftRay a ε (ρ + s)
    (∫⁻ s : ℝ in Ioi 0, ‖∫ t : ℝ in Ioc 0 (1 / 2),
      (((a * ρ : ℝ) : ℂ) * fourier 1 (θ t)) / (C t - Q s) * f t‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal ((2 * ρ / min 1 (4 * ρ)) * Real.pi) ^ (2 : ℕ) *
        ∫⁻ t : ℝ in Ioc 0 (1 / 2), ‖f t‖ₑ ^ (2 : ℕ) := by
  intro θ C Q
  let K := fun p : ℝ × ℝ => (((a * ρ : ℝ) : ℂ) * fourier 1 (θ p.2)) / (C p.2 - Q p.1)
  have hθ : Measurable θ := (continuous_kapaevExteriorJunctionHalfAngle hε σ).measurable
  have hC : Measurable C := (measurable_matchingCircle a (a * ρ)).comp hθ
  have hQ : Measurable Q := (measurable_scaledLeftRay a ε).comp (measurable_const.add measurable_id)
  have hW := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  have hK : Measurable K := by
    unfold K
    fun_prop
  have hm : 0 < min 1 (4 * ρ) := lt_min (by norm_num) (by positivity)
  have hB (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
      ‖K (s, t)‖ ≤ (2 * ρ / min 1 (4 * ρ)) / (s + t) :=
    (norm_kapaev_circle_exterior_cross_kernels_le ha hε hρ hσ hs ht).1
  exact inverse_sum_kernel_lintegral_square_on
    (S := Ioi 0) (T := Ioc 0 (1 / 2)) (K := K) (f := f)
    measurableSet_Ioi measurableSet_Ioc (fun _ hs => hs) (fun _ ht => ht.1)
    (div_nonneg (by positivity) hm.le) hK hf hB

set_option maxHeartbeats 650000 in
-- The literal integrals elaborate through two restricted measures.
/-- In the reverse direction the literal ray Cauchy integral on the entire exterior
half-line sends an L² density into either angular half with a uniform square bound. -/
theorem kapaev_exterior_to_circle_half_lintegral_square {a ε ρ σ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (hσ : |σ| = 1) {f : ℝ → ℂ} (hf : Measurable f) :
    let θ := kapaevExteriorJunctionHalfAngle hε σ
    let C := kapaevMatchingCircle a (a * ρ) ∘ θ
    let Q := fun s => kapaevAiryScaledLeftRay a ε (ρ + s)
    (∫⁻ t : ℝ in Ioc 0 (1 / 2), ‖∫ s : ℝ in Ioi 0,
      ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) / (Q s - C t) * f s‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal ((2 / min 1 (4 * ρ)) * Real.pi) ^ (2 : ℕ) *
        ∫⁻ s : ℝ in Ioi 0, ‖f s‖ₑ ^ (2 : ℕ) := by
  intro θ C Q
  let K := fun p : ℝ × ℝ =>
    ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) / (Q p.2 - C p.1)
  have hθ : Measurable θ := (continuous_kapaevExteriorJunctionHalfAngle hε σ).measurable
  have hC : Measurable C := (measurable_matchingCircle a (a * ρ)).comp hθ
  have hQ : Measurable Q := (measurable_scaledLeftRay a ε).comp (measurable_const.add measurable_id)
  have hK : Measurable K := by
    unfold K
    fun_prop
  have hm : 0 < min 1 (4 * ρ) := lt_min (by norm_num) (by positivity)
  have hB (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      ‖K (t, s)‖ ≤ (2 / min 1 (4 * ρ)) / (t + s) := by
    rw [add_comm t s]
    exact (norm_kapaev_circle_exterior_cross_kernels_le ha hε hρ hσ hs ht).2
  exact inverse_sum_kernel_lintegral_square_on
    (S := Ioc 0 (1 / 2)) (T := Ioi 0) (K := K) (f := f)
    measurableSet_Ioc measurableSet_Ioi (fun _ ht => ht.1) (fun _ hs => hs)
    (div_nonneg (by norm_num) hm.le) hK hf hB

end WP.Analysis.PainleveKapaevSaddleActual
