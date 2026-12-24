import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedMoments
import Mathlib.Probability.CentralLimitTheorem

/-! The pointwise Gaussian limit of the true marked law's centered
characteristic powers, with its actual two-coordinate quadratic form. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The original expected red-leaf mark at an ordinary vertex. -/
def actualBCMarkedRedMean : ℝ := ∫ m, (m.2 : ℝ) ∂actualBCMarkedOffspring

/-- The projection of the actual centered two-coordinate increment. -/
def actualBCMarkedCenteredProjection (t : ℝ × ℝ) (m : ℕ × ℕ) : ℝ :=
  t.1 * ((m.1 : ℝ) - 1) + t.2 * ((m.2 : ℝ) - actualBCMarkedRedMean)

/-- The actual quadratic form of the centered marked increment. -/
def actualBCMarkedProjectionVariance (t : ℝ × ℝ) : ℝ :=
  ∫ m, (actualBCMarkedCenteredProjection t m)^2 ∂actualBCMarkedOffspring

/-- The original marked characteristic function after centering its red
coordinate. Its modulus is the original uncentered one. -/
def actualBCMarkedCenteredCharacteristic (t : ℝ × ℝ) : ℂ :=
  actualBCMarkedOffspringCharacteristic t *
    Complex.exp (-((t.2 * actualBCMarkedRedMean : ℝ) : ℂ) * Complex.I)

private theorem marked_increment_integrable :
    Integrable (fun m : ℕ × ℕ => (m.1 : ℝ) - 1) actualBCMarkedOffspring := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have h := actualBCMarkedOffspring_increment_sq_integrable.add
    (integrable_const (1 : ℝ))
  refine h.mono' (measurable_of_countable _).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro m
  change ‖(m.1 : ℝ) - 1‖ ≤ ((m.1 : ℝ) - 1)^2 + 1
  rw [Real.norm_eq_abs, ← sq_abs]
  nlinarith [sq_nonneg (|(m.1 : ℝ) - 1| - 1 / 2)]

private theorem marked_red_integrable :
    Integrable (fun m : ℕ × ℕ => (m.2 : ℝ)) actualBCMarkedOffspring := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [actualBCMarkedOffspring_ae_red_le_one] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hm

private theorem actualBCMarkedCenteredProjection_mean_zero (t : ℝ × ℝ) :
    (∫ m, actualBCMarkedCenteredProjection t m ∂actualBCMarkedOffspring) = 0 := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hRed : Integrable (fun m : ℕ × ℕ => (m.2 : ℝ) - actualBCMarkedRedMean)
      actualBCMarkedOffspring := marked_red_integrable.sub (integrable_const actualBCMarkedRedMean)
  unfold actualBCMarkedCenteredProjection
  rw [integral_add (marked_increment_integrable.const_mul t.1) (hRed.const_mul t.2),
    integral_const_mul, integral_const_mul, actualBCMarkedOffspring_increment_mean_zero,
    integral_sub marked_red_integrable (integrable_const _), integral_const,
    probReal_univ, one_smul]
  simp [actualBCMarkedRedMean]

/-- The actual marked quadratic form is positive in all nonzero directions. -/
theorem actualBCMarkedProjectionVariance_pos (t : ℝ × ℝ) (ht : t.1 ≠ 0 ∨ t.2 ≠ 0) :
    0 < actualBCMarkedProjectionVariance t := by
  have h : (fun m => (actualBCMarkedCenteredProjection t m)^2) =
      fun m : ℕ × ℕ => (t.1 * ((m.1 : ℝ) - 1) + t.2 * (m.2 : ℝ) -
        t.2 * actualBCMarkedRedMean)^2 := by
    funext m
    unfold actualBCMarkedCenteredProjection
    ring
  unfold actualBCMarkedProjectionVariance
  rw [h]
  exact actualBCMarkedOffspring_affine_sq_integral_pos _ _ _ ht

private theorem centeredMarked_characteristic_projection (t : ℝ × ℝ) (a u : ℝ) :
    charFun (actualBCMarkedOffspring.map (fun m => a * actualBCMarkedCenteredProjection t m)) u =
      actualBCMarkedCenteredCharacteristic (u * a * t.1, u * a * t.2) := by
  let X (m : ℕ × ℕ) := a * actualBCMarkedCenteredProjection t m
  have hX : Measurable X := measurable_of_countable _
  change charFun (Measure.map X actualBCMarkedOffspring) u = _
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop),
    actualBCMarkedCenteredCharacteristic, actualBCMarkedOffspringCharacteristic,
    integerPairBridgeCharacteristic, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with m
  unfold X actualBCMarkedCenteredProjection integerPairBridgePhase integerBridgePhase
    actualBCMarkedOffspringStep
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Pointwise Gaussian convergence under the actual marked covariance,
with the original step number as the scaling index. -/
theorem actualBCMarkedCenteredCharacteristic_pow_tendsto (t : ℝ × ℝ) :
    Tendsto (fun n : ℕ => (actualBCMarkedCenteredCharacteristic
      ((Real.sqrt (n : ℝ))⁻¹ * t.1, (Real.sqrt (n : ℝ))⁻¹ * t.2)) ^ n) atTop
        (𝓝 (Complex.exp (-(actualBCMarkedProjectionVariance t : ℂ) / 2))) := by
  let μ := actualBCMarkedOffspring
  let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
  by_cases ht : t.1 ≠ 0 ∨ t.2 ≠ 0
  · let σ := Real.sqrt (actualBCMarkedProjectionVariance t)
    have hVar := actualBCMarkedProjectionVariance_pos t ht
    have hσ : 0 < σ := Real.sqrt_pos.2 hVar
    let X (m : ℕ × ℕ) := σ⁻¹ * actualBCMarkedCenteredProjection t m
    have hX : Measurable X := measurable_of_countable _
    have h0 : (∫ m, X m ∂μ) = 0 := by
      unfold X μ
      rw [integral_const_mul, actualBCMarkedCenteredProjection_mean_zero, mul_zero]
    have h1 : (∫ m, (X ^ 2) m ∂μ) = 1 := by
      have hσ2 : σ^2 = actualBCMarkedProjectionVariance t := Real.sq_sqrt hVar.le
      simp only [Pi.pow_apply, X, mul_pow, integral_const_mul, μ, inv_pow]
      change (σ ^ 2)⁻¹ * actualBCMarkedProjectionVariance t = 1
      rw [← hσ2]
      exact inv_mul_cancel₀ (pow_ne_zero _ hσ.ne')
    have hPhase (u : ℝ) : charFun (μ.map X) u =
        actualBCMarkedCenteredCharacteristic (u * σ⁻¹ * t.1, u * σ⁻¹ * t.2) := by
      exact centeredMarked_characteristic_projection t σ⁻¹ u
    have h := ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow hX.aemeasurable h0 h1 σ
    simp only [hPhase, mul_assoc, mul_inv_cancel₀ hσ.ne', mul_one] at h
    have hσC : (σ : ℂ)^2 = (actualBCMarkedProjectionVariance t : ℂ) := by
      exact_mod_cast (Real.sq_sqrt hVar.le : σ^2 = actualBCMarkedProjectionVariance t)
    simpa only [hσC] using h
  · push Not at ht
    have hzero : t = (0, 0) := Prod.ext ht.1 ht.2
    subst t
    have hV : actualBCMarkedProjectionVariance (0, 0) = 0 := by
      simp [actualBCMarkedProjectionVariance, actualBCMarkedCenteredProjection]
    have hΦ : actualBCMarkedCenteredCharacteristic (0, 0) = 1 := by
      simp [actualBCMarkedCenteredCharacteristic, actualBCMarkedOffspringCharacteristic,
        integerPairBridgeCharacteristic, integerPairBridgePhase, integerBridgePhase]
    simp [hV, hΦ]

end WP.V5.Brownian.BC.OrdinaryOffspring
