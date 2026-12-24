import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeWordMoments

/-! Fourth moments for weighted increments of the original arity walk. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The exact weighted arity moments in the original word measure. -/
def actualMarkedWeightedArityMoment {n : ℕ} (a : Fin n → ℝ) (p : ℕ) : ℝ :=
  ∫ x : Fin n → ℕ × ℕ, (actualMarkedWeightedAritySum a x)^p ∂actualMarkedWordProbability n

private theorem actualMarkedWeightedAritySum_partition (m k : ℕ) (a : Fin (m + k) → ℝ)
    (x : Fin (m + k) → ℕ × ℕ) :
    actualMarkedWeightedAritySum a x =
      actualMarkedWeightedAritySum (a ∘ Fin.castAdd k) (actualMarkedWordPartition m k x).1 +
        actualMarkedWeightedAritySum (a ∘ Fin.natAdd m) (actualMarkedWordPartition m k x).2 := by
  unfold actualMarkedWeightedAritySum
  rw [Fin.sum_univ_add]
  rfl

private theorem actualMarkedWeightedArityMoment_add (m k : ℕ) (a : Fin (m + k) → ℝ) (p : ℕ) :
    actualMarkedWeightedArityMoment a p =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) *
        actualMarkedWeightedArityMoment (a ∘ Fin.castAdd k) i *
        actualMarkedWeightedArityMoment (a ∘ Fin.natAdd m) (p - i) := by
  let μ := actualMarkedWordProbability m
  let ν := actualMarkedWordProbability k
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let f := actualMarkedWeightedAritySum (a ∘ Fin.castAdd k)
  let g := actualMarkedWeightedAritySum (a ∘ Fin.natAdd m)
  have hMap : (∫ x, (actualMarkedWeightedAritySum a x)^p ∂actualMarkedWordProbability (m + k)) =
      ∫ y, (f y.1 + g y.2)^p ∂(μ.prod ν) := by
    rw [← (measurePreserving_actualMarkedWordPartition m k).integral_comp'
      (fun y => (f y.1 + g y.2)^p)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      congrArg (fun t : ℝ => t^p) (actualMarkedWeightedAritySum_partition m k a x)
  unfold actualMarkedWeightedArityMoment
  rw [hMap]
  exact integral_prod_add_pow_eq_sum f g p
    (actualMarkedWeightedAritySum_pow_integrable _) (actualMarkedWeightedAritySum_pow_integrable _)

private theorem actualMarkedWeightedArityMoment_zero_order {n : ℕ} (a : Fin n → ℝ) :
    actualMarkedWeightedArityMoment a 0 = 1 := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  simp [actualMarkedWeightedArityMoment]

private theorem actualMarkedWeightedArityMoment_zero_length (a : Fin 0 → ℝ) (p : ℕ) :
    actualMarkedWeightedArityMoment a p = (0 : ℝ)^p := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  simp [actualMarkedWeightedArityMoment, actualMarkedWeightedAritySum]

private theorem actualMarkedWeightedArityMoment_one (a : Fin 1 → ℝ) (p : ℕ) :
    actualMarkedWeightedArityMoment a p = (a 0)^p * actualMarkedWordArityMoment 1 p := by
  unfold actualMarkedWeightedArityMoment actualMarkedWordArityMoment
  simp only [actualMarkedWeightedAritySum, actualMarkedWordAritySum, Fin.sum_univ_one, mul_pow]
  rw [integral_const_mul]

private theorem actualMarkedWeightedArityMoment_mean {n : ℕ} (a : Fin n → ℝ) :
    actualMarkedWeightedArityMoment a 1 = 0 := by
  induction n with
  | zero => simp [actualMarkedWeightedArityMoment_zero_length]
  | succ n ih =>
    rw [actualMarkedWeightedArityMoment_add n 1 a 1]
    norm_num [Finset.sum_range_succ, actualMarkedWeightedArityMoment_zero_order, ih,
      actualMarkedWeightedArityMoment_one, actualMarkedWordArityMoment_mean]

private theorem actualMarkedWeightedArityMoment_variance {n : ℕ} (a : Fin n → ℝ) :
    actualMarkedWeightedArityMoment a 2 =
      actualBCMarkedProjectionVariance (1, 0) * (∑ i, (a i)^2) := by
  induction n with
  | zero => simp [actualMarkedWeightedArityMoment_zero_length]
  | succ n ih =>
    rw [actualMarkedWeightedArityMoment_add n 1 a 2, Fin.sum_univ_add]
    norm_num [Finset.sum_range_succ, actualMarkedWeightedArityMoment_zero_order, ih,
      actualMarkedWeightedArityMoment_mean, actualMarkedWeightedArityMoment_one,
      actualMarkedWordArityMoment_variance, Fin.sum_univ_one, Function.comp_apply,
      actualMarkedWordArityMoment_zero_order]
    ring

private theorem actualMarkedWeightedArityMoment_four {n : ℕ} (a : Fin n → ℝ) :
    actualMarkedWeightedArityMoment a 4 =
      (actualMarkedWordArityMoment 1 4 - 3 * actualBCMarkedProjectionVariance (1, 0)^2) *
        (∑ i, (a i)^4) + 3 * actualBCMarkedProjectionVariance (1, 0)^2 * (∑ i, (a i)^2)^2 := by
  induction n with
  | zero => simp [actualMarkedWeightedArityMoment_zero_length]
  | succ n ih =>
    rw [actualMarkedWeightedArityMoment_add n 1 a 4, Fin.sum_univ_add, Fin.sum_univ_add]
    norm_num [Finset.sum_range_succ, actualMarkedWeightedArityMoment_zero_order, ih,
      actualMarkedWeightedArityMoment_mean, actualMarkedWeightedArityMoment_one,
      actualMarkedWordArityMoment_variance, actualMarkedWeightedArityMoment_variance,
      Fin.sum_univ_one, Function.comp_apply, show Nat.choose 4 2 = 6 by decide,
      actualMarkedWordArityMoment_zero_order, actualMarkedWordArityMoment_mean]
    ring

/-- A uniform fourth-moment bound for all weighted increments of the
original arity walk, with the sum of squared weights as the time scale. -/
theorem actualMarkedWeightedArityMoment_four_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ a : Fin n → ℝ,
      actualMarkedWeightedArityMoment a 4 ≤ C * (∑ i, (a i)^2)^2 := by
  let M := actualMarkedWordArityMoment 1 4
  let V := actualBCMarkedProjectionVariance (1, 0)
  have hM : 0 ≤ M := by
    unfold M actualMarkedWordArityMoment
    exact integral_nonneg fun x => by positivity
  refine ⟨M + 3 * V^2, by positivity, fun n a => ?_⟩
  let q := ∑ i, (a i)^2
  let r := ∑ i, (a i)^4
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => by positivity
  have hqr : r ≤ q^2 := by
    have hOne (i : Fin n) : (a i)^2 ≤ q :=
      Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
    calc
      r ≤ ∑ i : Fin n, (a i)^2 * q := Finset.sum_le_sum fun i _ => by
        have h := mul_le_mul_of_nonneg_left (hOne i) (sq_nonneg (a i))
        convert h using 1
        ring
      _ = q^2 := by rw [← Finset.sum_mul, pow_two]
  rw [actualMarkedWeightedArityMoment_four]
  change (M - 3 * V^2) * r + 3 * V^2 * q^2 ≤ (M + 3 * V^2) * q^2
  have h1 := mul_le_mul_of_nonneg_left hqr hM
  have h2 := mul_nonneg (show 0 ≤ 3 * V^2 by positivity) hr
  nlinarith

end WP.V5.Brownian.BC.OrdinaryOffspring
