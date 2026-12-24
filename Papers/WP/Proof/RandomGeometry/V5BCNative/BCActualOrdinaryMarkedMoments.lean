import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedFourier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringMoments

/-! The original joint marked increment has finite quadratic projections,
centered first coordinate, and nondegenerate covariance. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- Each vertex of the actual joint offspring law contributes at most one
physical red leaf. -/
theorem actualBCMarkedOffspring_ae_red_le_one : ∀ᵐ m ∂actualBCMarkedOffspring, m.2 ≤ 1 := by
  rw [actualBCMarkedOffspring]
  apply Measure.ae_sum_iff.mpr
  rintro ⟨k, e⟩
  by_cases h : e ≤ 1
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact h
  · rw [ordinaryMarkedOffspringWeight_eq_zero_of_two_le _ _ (by omega), zero_smul]
    simp

/-- The square of the actual marked law's first increment is integrable. -/
theorem actualBCMarkedOffspring_increment_sq_integrable :
    Integrable (fun m : ℕ × ℕ => ((m.1 : ℝ) - 1) ^ 2) actualBCMarkedOffspring := by
  let f (m : ℕ × ℕ) : ℤ := (actualBCMarkedOffspringStep m).1
  have hf : Measurable f := measurable_of_countable _
  have hMap : actualBCMarkedOffspring.map f = actualBCOffspringIncrement :=
    actualBCMarkedOffspring_map_increment
  have hSq := actualBCOffspringIncrement_integrable_sq
  rw [← hMap] at hSq
  simpa only [Function.comp_def, f, actualBCMarkedOffspringStep, Int.cast_sub,
    Int.cast_natCast, Int.cast_one] using hSq.comp_measurable hf

/-- The original joint law keeps the centered offspring increment. -/
theorem actualBCMarkedOffspring_increment_mean_zero :
    (∫ m, ((m.1 : ℝ) - 1) ∂actualBCMarkedOffspring) = 0 := by
  let f (m : ℕ × ℕ) : ℤ := (actualBCMarkedOffspringStep m).1
  have hf : Measurable f := measurable_of_countable _
  have hMap : actualBCMarkedOffspring.map f = actualBCOffspringIncrement :=
    actualBCMarkedOffspring_map_increment
  have hRead : (fun m : ℕ × ℕ => ((m.1 : ℝ) - 1)) = fun m => (f m : ℝ) := by
    funext m
    simp [f, actualBCMarkedOffspringStep]
  rw [hRead, ← integral_map hf.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    hMap]
  exact actualBCOffspringIncrement_mean_zero

/-- Every real affine projection of the actual two-coordinate increment
has an integrable square. -/
theorem actualBCMarkedOffspring_affine_sq_integrable (r s c : ℝ) :
    Integrable (fun m : ℕ × ℕ => (r * ((m.1 : ℝ) - 1) + s * (m.2 : ℝ) - c)^2)
      actualBCMarkedOffspring := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hDom : Integrable (fun m : ℕ × ℕ =>
      (2 * r^2) * ((m.1 : ℝ) - 1)^2 + 2 * (|s| + |c|)^2) actualBCMarkedOffspring :=
    (actualBCMarkedOffspring_increment_sq_integrable.const_mul (2 * r^2)).add
      (integrable_const (2 * (|s| + |c|)^2))
  refine hDom.mono' (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [actualBCMarkedOffspring_ae_red_le_one] with m hMark
  have hZ : (m.2 : ℝ) ≤ 1 := by exact_mod_cast hMark
  have hAbs : |s * (m.2 : ℝ) - c| ≤ |s| + |c| := by
    calc
      _ ≤ |s * (m.2 : ℝ)| + |c| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (m.2 : ℝ) from Nat.cast_nonneg _)]
        have hMul : |s| * (m.2 : ℝ) ≤ |s| := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hZ (abs_nonneg s)
        exact add_le_add hMul le_rfl
  have hSq := (sq_le_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg s) (abs_nonneg c))).mpr hAbs
  rw [sq_abs] at hSq
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (r * ((m.1 : ℝ) - 1) - (s * (m.2 : ℝ) - c))]

/-- Every nonconstant direction of the actual two-coordinate law has a
strictly positive expected square, at every choice of center. -/
theorem actualBCMarkedOffspring_affine_sq_integral_pos (r s c : ℝ) (h : r ≠ 0 ∨ s ≠ 0) :
    0 < ∫ m : ℕ × ℕ, (r * ((m.1 : ℝ) - 1) + s * (m.2 : ℝ) - c)^2 ∂actualBCMarkedOffspring := by
  by_contra! hLe
  have hZero : (∫ m : ℕ × ℕ, (r * ((m.1 : ℝ) - 1) + s * (m.2 : ℝ) - c)^2
      ∂actualBCMarkedOffspring) = 0 :=
    le_antisymm hLe (integral_nonneg (fun _ => sq_nonneg _))
  have hAe := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (actualBCMarkedOffspring_affine_sq_integrable r s c)).mp hZero
  have hEq : ∀ᵐ m ∂actualBCMarkedOffspring, r * ((m.1 : ℝ) - 1) + s * (m.2 : ℝ) = c := by
    filter_upwards [hAe] with m hm
    change (r * ((m.1 : ℝ) - 1) + s * (m.2 : ℝ) - c)^2 = 0 at hm
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hm)
  obtain ⟨hr, hs, _⟩ := actualBCMarkedOffspring_linear_ae_eq_const r s c hEq
  exact h.elim (fun hr' => hr' hr) (fun hs' => hs' hs)

end WP.V5.Brownian.BC.OrdinaryOffspring
