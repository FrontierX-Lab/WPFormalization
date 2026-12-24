import Mathlib.Analysis.MeanInequalities
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeBlockLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeHigherMoments

/-! Exact moments of the original unconditioned walk blocks. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The real arity-coordinate displacement of the original marked word. -/
def actualMarkedWordAritySum {n : ℕ} (x : Fin n → ℕ × ℕ) : ℝ :=
  ∑ i, (((x i).1 : ℝ) - 1)

/-- A weighted sum of the real arity displacements of the original word. -/
def actualMarkedWeightedAritySum {n : ℕ} (a : Fin n → ℝ) (x : Fin n → ℕ × ℕ) : ℝ :=
  ∑ i, a i * (((x i).1 : ℝ) - 1)

/-- Every weighted original word sum is integrable to every polynomial power. -/
theorem actualMarkedWeightedAritySum_pow_integrable {n : ℕ} (a : Fin n → ℝ) (p : ℕ) :
    Integrable (fun x : Fin n → ℕ × ℕ => (actualMarkedWeightedAritySum a x)^p)
      (actualMarkedWordProbability n) := by
  let μ := actualBCMarkedOffspring
  let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
  let ν := actualMarkedWordProbability n
  by_cases hP : p = 0
  · subst p
    simpa only [pow_zero] using (integrable_const (μ := ν) (1 : ℝ))
  · let F (i : Fin n) (x : Fin n → ℕ × ℕ) := |a i * (((x i).1 : ℝ) - 1)|^p
    have hF : Integrable (fun m : ℕ × ℕ => |(m.1 : ℝ) - 1|^p) μ :=
      actualBCMarkedOffspring_increment_abs_pow_integrable p
    have hEach (i : Fin n) : Integrable (F i) ν := by
      have hEval := (measurePreserving_eval (μ := fun _ : Fin n => μ)
        i).integrable_comp_of_integrable hF
      simpa only [F, abs_mul, mul_pow, Function.comp_apply] using hEval.const_mul (|a i|^p)
    have hInt := integrable_finsetSum Finset.univ (fun i _ => hEach i)
    let C := (n : ℝ)^((p : ℝ) - 1)
    refine (hInt.const_mul C).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    let y : Fin n → ℝ := fun i => a i * (((x i).1 : ℝ) - 1)
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hJensen := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ y hp
    simp only [Real.rpow_natCast, Finset.card_univ, Fintype.card_fin] at hJensen
    have hAbs := Finset.abs_sum_le_sum_abs y Finset.univ
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hAbs p).trans hJensen

/-- The unweighted original word sum has every polynomial moment. -/
theorem actualMarkedWordAritySum_pow_integrable (n p : ℕ) :
    Integrable (fun x : Fin n → ℕ × ℕ => (actualMarkedWordAritySum x)^p)
      (actualMarkedWordProbability n) := by
  simpa only [actualMarkedWeightedAritySum, actualMarkedWordAritySum, one_mul] using
    actualMarkedWeightedAritySum_pow_integrable (fun _ : Fin n => 1) p

/-- Independent original blocks add their literal arity displacement. -/
theorem actualMarkedWordAritySum_partition (m k : ℕ) (x : Fin (m + k) → ℕ × ℕ) :
    actualMarkedWordAritySum x = actualMarkedWordAritySum (actualMarkedWordPartition m k x).1 +
      actualMarkedWordAritySum (actualMarkedWordPartition m k x).2 := by
  unfold actualMarkedWordAritySum
  rw [Fin.sum_univ_add]
  rfl

/-- The ordinary moments of the actual traversal displacement. -/
def actualMarkedWordArityMoment (n p : ℕ) : ℝ :=
  ∫ x : Fin n → ℕ × ℕ, (actualMarkedWordAritySum x)^p ∂actualMarkedWordProbability n

/-- Binomial expansion of a moment over an independent product. -/
theorem integral_prod_add_pow_eq_sum {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ν : Measure V} [SFinite μ] [SFinite ν] (F : U → ℝ) (G : V → ℝ)
    (p : ℕ) (hF : ∀ i : ℕ, Integrable (fun x => (F x)^i) μ)
    (hG : ∀ i : ℕ, Integrable (fun y => (G y)^i) ν) :
    (∫ z : U × V, (F z.1 + G z.2)^p ∂(μ.prod ν)) =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) *
        (∫ x, (F x)^i ∂μ) * (∫ y, (G y)^(p - i) ∂ν) := by
  let g (i : ℕ) (z : U × V) := (p.choose i : ℝ) * ((F z.1)^i * (G z.2)^(p - i))
  have hg (i : ℕ) : Integrable (g i) (μ.prod ν) :=
    ((hF i).mul_prod (hG (p - i))).const_mul _
  have hFn (z : U × V) : (F z.1 + G z.2)^p = ∑ i ∈ Finset.range (p + 1), g i z := by
    unfold g
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hFn]
  rw [integral_finsetSum _ (fun i _ => hg i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [integral_const_mul, integral_prod_mul (fun x => (F x)^i) (fun y => (G y)^(p - i))]
  ring

/-- Moments of the original word sum split exactly by its two original independent blocks. -/
theorem actualMarkedWordArityMoment_add (m k p : ℕ) :
    actualMarkedWordArityMoment (m + k) p =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) *
        actualMarkedWordArityMoment m i * actualMarkedWordArityMoment k (p - i) := by
  let μ := actualMarkedWordProbability m
  let ν := actualMarkedWordProbability k
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let F (y : (Fin m → ℕ × ℕ) × (Fin k → ℕ × ℕ)) :=
    (actualMarkedWordAritySum y.1 + actualMarkedWordAritySum y.2)^p
  have hMap : (∫ x, (actualMarkedWordAritySum x)^p ∂actualMarkedWordProbability (m + k)) =
      ∫ y, F y ∂(μ.prod ν) := by
    rw [← (measurePreserving_actualMarkedWordPartition m k).integral_comp' F]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change (actualMarkedWordAritySum x)^p = F (actualMarkedWordPartition m k x)
      unfold F
      rw [actualMarkedWordAritySum_partition m k x]
  unfold actualMarkedWordArityMoment
  rw [hMap]
  exact integral_prod_add_pow_eq_sum _ _ p (actualMarkedWordAritySum_pow_integrable m)
    (actualMarkedWordAritySum_pow_integrable k)

/-- The one-vertex moment is the genuine moment of its original marked law. -/
theorem actualMarkedWordArityMoment_one (p : ℕ) :
    actualMarkedWordArityMoment 1 p =
      ∫ m : ℕ × ℕ, ((m.1 : ℝ) - 1)^p ∂actualBCMarkedOffspring := by
  let μ := actualBCMarkedOffspring
  let : IsProbabilityMeasure μ := actualBCMarkedOffspring_probability
  let ν := actualMarkedWordProbability 1
  let f (m : ℕ × ℕ) : ℝ := ((m.1 : ℝ) - 1)^p
  have he : MeasurePreserving (Function.eval (0 : Fin 1)) ν μ :=
    measurePreserving_eval (μ := fun _ : Fin 1 => μ) 0
  change (∫ x, (actualMarkedWordAritySum x)^p ∂ν) = ∫ m, f m ∂μ
  simp only [actualMarkedWordAritySum, Fin.sum_univ_one]
  change (∫ x, f (Function.eval (0 : Fin 1) x) ∂ν) = _
  rw [← integral_map he.measurable.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, he.map_eq]

/-- The zero-order moment is the mass of the original probability measure. -/
theorem actualMarkedWordArityMoment_zero_order (n : ℕ) :
    actualMarkedWordArityMoment n 0 = 1 := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  simp [actualMarkedWordArityMoment]

private theorem actualMarkedWordArityMoment_zero_length (p : ℕ) :
    actualMarkedWordArityMoment 0 p = (0 : ℝ)^p := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  simp [actualMarkedWordArityMoment, actualMarkedWordAritySum]

/-- All actual unconditioned walk blocks are centered. -/
theorem actualMarkedWordArityMoment_mean (n : ℕ) : actualMarkedWordArityMoment n 1 = 0 := by
  have hOne : actualMarkedWordArityMoment 1 1 = 0 := by
    rw [actualMarkedWordArityMoment_one]
    simpa only [pow_one] using actualBCMarkedOffspring_increment_mean_zero
  induction n with
  | zero => simp [actualMarkedWordArityMoment_zero_length]
  | succ n ih =>
    rw [actualMarkedWordArityMoment_add n 1 1]
    norm_num [Finset.sum_range_succ, ih, hOne, actualMarkedWordArityMoment_zero_order]

private theorem actualArityOneMomentVariance :
    actualMarkedWordArityMoment 1 2 = actualBCMarkedProjectionVariance (1, 0) := by
  rw [actualMarkedWordArityMoment_one]
  unfold actualBCMarkedProjectionVariance actualBCMarkedCenteredProjection
  simp

/-- The second moment of an actual word block is its length times the
arity variance of the original marked steps. -/
theorem actualMarkedWordArityMoment_variance (n : ℕ) :
    actualMarkedWordArityMoment n 2 = (n : ℝ) * actualBCMarkedProjectionVariance (1, 0) := by
  induction n with
  | zero => simp [actualMarkedWordArityMoment_zero_length]
  | succ n ih =>
    rw [actualMarkedWordArityMoment_add n 1 2]
    norm_num [Finset.sum_range_succ, actualMarkedWordArityMoment_zero_order,
      actualMarkedWordArityMoment_mean, actualArityOneMomentVariance, ih, Nat.cast_succ]
    ring

/-- Exact fourth moment of the original arity process on a finite block. -/
theorem actualMarkedWordArityMoment_four (n : ℕ) :
    actualMarkedWordArityMoment n 4 =
      (n : ℝ) * actualMarkedWordArityMoment 1 4 +
        3 * (n : ℝ) * ((n : ℝ) - 1) * actualBCMarkedProjectionVariance (1, 0)^2 := by
  induction n with
  | zero => simp [actualMarkedWordArityMoment_zero_length]
  | succ n ih =>
    rw [actualMarkedWordArityMoment_add n 1 4]
    norm_num [Finset.sum_range_succ, actualMarkedWordArityMoment_zero_order,
      actualMarkedWordArityMoment_mean, actualArityOneMomentVariance,
      actualMarkedWordArityMoment_variance, ih, Nat.cast_succ, show Nat.choose 4 2 = 6 by decide]
    ring

/-- A single quadratic fourth-moment bound for the original traversal
increments over every independent block. -/
theorem actualMarkedWordArityMoment_four_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, actualMarkedWordArityMoment n 4 ≤ C * (n : ℝ)^2 := by
  let M := actualMarkedWordArityMoment 1 4
  let V := actualBCMarkedProjectionVariance (1, 0)
  have hM : 0 ≤ M := by
    unfold M actualMarkedWordArityMoment
    exact integral_nonneg fun x => by positivity
  refine ⟨M + 3 * V^2, by positivity, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, actualMarkedWordArityMoment_zero_length]
  · have hN : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hSq : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
    have hA := mul_le_mul_of_nonneg_right hSq hM
    have hB := mul_le_mul_of_nonneg_left (show (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ)^2
      by nlinarith) (show 0 ≤ 3 * V^2 by positivity)
    rw [actualMarkedWordArityMoment_four]
    change (n : ℝ) * M + 3 * (n : ℝ) * ((n : ℝ) - 1) * V^2 ≤
      (M + 3 * V^2) * (n : ℝ)^2
    nlinarith


end WP.V5.Brownian.BC.OrdinaryOffspring
