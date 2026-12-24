import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingMoment
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityExcursionLimit
import Mathlib.Algebra.BigOperators.Intervals

/-! The exact right-sibling mean is half the original arity variance. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private theorem rightSiblingCount_integrable :
    Integrable (fun k : ℕ => (k : ℝ)) actualOrdinaryRightSiblingStepLaw := by
  obtain ⟨δ, hδ, hFinite⟩ := actualOrdinaryRightSiblingStepLaw_exponential_moment
  have hMeas : Measurable (fun k : ℕ => Real.exp (δ * (k : ℝ))) := measurable_of_countable _
  have hExp : Integrable (fun k : ℕ => Real.exp (δ * (k : ℝ)))
      actualOrdinaryRightSiblingStepLaw :=
    (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).1 hFinite
  refine (hExp.const_mul δ⁻¹).mono_nonneg (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
  filter_upwards with k
  change (k : ℝ) ≤ δ⁻¹ * Real.exp (δ * (k : ℝ))
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hδ).2
  rw [mul_comm]
  linarith [Real.add_one_le_exp (δ * (k : ℝ))]

private theorem cast_fin_sum_rightSibling (k : ℕ) :
    2 * (∑ i : Fin k, (i.val : ℝ)) = ((k : ℝ) - 1)^2 + ((k : ℝ) - 1) := by
  by_cases hk : k = 0
  · subst k
    norm_num
  have hNat : (∑ i : Fin k, i.val) * 2 = k * (k - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j) k]
    exact Finset.sum_range_id_mul_two k
  have h := congrArg (fun n : ℕ => (n : ℝ)) hNat
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one] at h
  nlinarith

private theorem rightSiblingMean_tsum :
    actualOrdinaryRightSiblingMean =
      ∑' k : ℕ, (rawOffspringWeight k).toReal * ∑ i : Fin k, (i.val : ℝ) := by
  change (∫ k : ℕ, (k : ℝ) ∂actualOrdinaryRightSiblingStepLaw) = _
  have hInt := rightSiblingCount_integrable
  unfold actualOrdinaryRightSiblingStepLaw at hInt ⊢
  rw [integral_sum_measure hInt]
  apply tsum_congr
  intro k
  rw [integral_smul_measure, smul_eq_mul]
  congr 1
  have h := integral_sum_dirac (f := fun n : ℕ => (n : ℝ))
    (x := fun i : Fin k => i.val) (c := fun _ => (1 : ℝ≥0∞)) (fun _ => ENNReal.one_ne_top)
  simpa only [one_smul, ENNReal.toReal_one, tsum_fintype] using h

/-- The original one-step right-sibling mean equals half the genuine
centered arity variance, in the same normalization as the excursion. -/
theorem actualOrdinaryRightSiblingMean_eq_arityScale :
    2 * actualOrdinaryRightSiblingMean = arityScale^2 := by
  let μ := actualBCOffspringIncrement
  have hFin (k : ℕ) : rawOffspringWeight k ≠ ∞ :=
    ENNReal.ne_top_of_tsum_ne_top (by rw [original_unmarked_offspring_total_one]; simp) k
  have hFinMean : (∑' k : ℕ, (k : ℝ≥0∞) * rawOffspringWeight k) ≠ ∞ := by
    rw [original_ordinary_offspring_mean_one]
    exact ENNReal.one_ne_top
  have hTotal := ENNReal.hasSum_toReal
    (show (∑' k, rawOffspringWeight k) ≠ ∞ by
      rw [original_unmarked_offspring_total_one]
      exact ENNReal.one_ne_top)
  have hMean := ENNReal.hasSum_toReal hFinMean
  rw [← ENNReal.tsum_toReal_eq hFin, original_unmarked_offspring_total_one,
    ENNReal.toReal_one] at hTotal
  rw [← ENNReal.tsum_toReal_eq (fun k => ENNReal.ne_top_of_tsum_ne_top hFinMean k),
    original_ordinary_offspring_mean_one, ENNReal.toReal_one] at hMean
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hMean
  have hLinear : HasSum (fun k : ℕ => (rawOffspringWeight k).toReal * ((k : ℝ) - 1)) 0 := by
    convert hMean.sub hTotal using 1
    · funext k
      ring
    · ring
  have hSquare := actualBCOffspringIncrement_integrable_sq
  rw [actualBCOffspringIncrement_eq_weighted_atoms] at hSquare
  have hSquareSum : Summable (fun k : ℕ => (rawOffspringWeight k).toReal * ((k : ℝ) - 1)^2) := by
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (_ : ℝ))] using (integrable_sum_dirac_iff hFin).1 hSquare
  have hVar : actualBCMarkedProjectionVariance (1, 0) = ∫ z : ℤ, (z : ℝ)^2 ∂μ := by
    unfold actualBCMarkedProjectionVariance
    change _ = ∫ z : ℤ, (z : ℝ)^2 ∂actualBCOffspringIncrement
    rw [← actualBCMarkedOffspring_map_increment, integral_map
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    simp [actualBCMarkedCenteredProjection, actualBCMarkedOffspringStep]
  have hSquareIntegral : (∫ z : ℤ, (z : ℝ)^2 ∂μ) =
      ∑' k : ℕ, (rawOffspringWeight k).toReal * ((k : ℝ) - 1)^2 := by
    change (∫ z : ℤ, (z : ℝ)^2 ∂actualBCOffspringIncrement) = _
    rw [actualBCOffspringIncrement_eq_weighted_atoms, integral_sum_dirac hFin]
    simp [smul_eq_mul]
  rw [arityScale, Real.sq_sqrt
    (actualBCMarkedProjectionVariance_pos (1, 0) (Or.inl one_ne_zero)).le,
    hVar, hSquareIntegral, rightSiblingMean_tsum, ← tsum_mul_left]
  calc
    _ = ∑' k : ℕ, ((rawOffspringWeight k).toReal * ((k : ℝ) - 1)^2 +
        (rawOffspringWeight k).toReal * ((k : ℝ) - 1)) := by
      apply tsum_congr
      intro k
      rw [← mul_left_comm, cast_fin_sum_rightSibling, mul_add]
    _ = _ := by
      rw [hSquareSum.tsum_add hLinear.summable, hLinear.tsum_eq, add_zero]

/-- The genuine right-sibling mean is strictly positive. -/
theorem actualOrdinaryRightSiblingMean_pos : 0 < actualOrdinaryRightSiblingMean := by
  have hScale : 0 < arityScale := Real.sqrt_pos.2
    (actualBCMarkedProjectionVariance_pos (1, 0) (Or.inl one_ne_zero))
  have h := actualOrdinaryRightSiblingMean_eq_arityScale
  linarith [sq_pos_of_pos hScale]

end WP.V5.Brownian.BC.OrdinaryOffspring
