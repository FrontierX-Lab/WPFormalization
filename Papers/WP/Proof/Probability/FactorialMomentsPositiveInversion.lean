import Papers.WP.Proof.Probability.FactorialMomentsPositiveBonferroni
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Weighted factorial-moment inversion on a countable state space. -/
noncomputable section
namespace WP.Probability
open MeasureTheory Filter Finset Set
open scoped Topology ENNReal NNReal

lemma weighted_factorialAtomPolynomial (w : ℝ) (k m x : ℕ) :
    w * factorialAtomPolynomial k m x =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j / ((k.factorial : ℝ) * (j.factorial : ℝ))) *
          (w * (x.descFactorial (k + j) : ℝ)) := by
  unfold factorialAtomPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma integrable_weighted_factorialAtomPolynomial {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : Ω → ℝ) (X : Ω → ℕ) (k m : ℕ)
    (h : ∀ j ∈ Finset.range (m + 1),
      Integrable (fun ω => W ω * ((X ω).descFactorial (k + j) : ℝ)) μ) :
    Integrable (fun ω => W ω * factorialAtomPolynomial k m (X ω)) μ := by
  simp_rw [weighted_factorialAtomPolynomial]
  exact integrable_finsetSum _ (fun j hj => (h j hj).const_mul _)

lemma integral_weighted_factorialAtomPolynomial {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : Ω → ℝ) (X : Ω → ℕ) (k m : ℕ)
    (h : ∀ j ∈ Finset.range (m + 1),
      Integrable (fun ω => W ω * ((X ω).descFactorial (k + j) : ℝ)) μ) :
    (∫ ω, W ω * factorialAtomPolynomial k m (X ω) ∂μ) =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j / ((k.factorial : ℝ) * (j.factorial : ℝ))) *
          (∫ ω, W ω * ((X ω).descFactorial (k + j) : ℝ) ∂μ) := by
  simp_rw [weighted_factorialAtomPolynomial]
  rw [integral_finsetSum _ (fun j hj => (h j hj).const_mul _)]
  simp only [integral_const_mul]

/-- Weighted factorial moments determine the limiting mass of every atom.
The weight is arbitrary and nonnegative, allowing subsequent inversion of
the remaining coordinates of a mixed moment. -/
theorem tendsto_weighted_atom_integral_of_factorialMoments
    {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : ℕ → Measure Ω) (W : Ω → ℝ) (X : Ω → ℕ) (c r : ℝ)
    (hW : ∀ ω, 0 ≤ W ω)
    (hint : ∀ m, ∀ᶠ n in atTop,
      Integrable (fun ω => W ω * ((X ω).descFactorial m : ℝ)) (μ n))
    (hmom : ∀ m, Tendsto
      (fun n => ∫ ω, W ω * ((X ω).descFactorial m : ℝ) ∂μ n)
      atTop (𝓝 (c * r ^ m))) (k : ℕ) :
    Tendsto (fun n => ∫ ω, if X ω = k then W ω else 0 ∂μ n) atTop
      (𝓝 (c * (Real.exp (-r) * r ^ k / (k.factorial : ℝ)))) := by
  let P : ℕ → ℕ → ℝ := fun m n =>
    ∫ ω, W ω * factorialAtomPolynomial k m (X ω) ∂μ n
  let L : ℕ → ℝ := fun m => c *
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * r ^ (k + j) /
      ((k.factorial : ℝ) * (j.factorial : ℝ))
  have hfinite (m : ℕ) : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m + 1),
      Integrable (fun ω => W ω * ((X ω).descFactorial (k + j) : ℝ)) (μ n) :=
    (eventually_all_finset _).mpr fun j _ => hint (k + j)
  have hP (m : ℕ) : Tendsto (P m) atTop (𝓝 (L m)) := by
    have hs := tendsto_finsetSum (Finset.range (m + 1)) (fun j _ =>
      (hmom (k + j)).const_mul ((-1 : ℝ) ^ j /
        ((k.factorial : ℝ) * (j.factorial : ℝ))))
    have he : (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j / ((k.factorial : ℝ) * (j.factorial : ℝ)) * (c * r ^ (k + j))) = L m := by
      dsimp [L]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he] at hs
    apply hs.congr'
    filter_upwards [hfinite m] with n hn
    exact (integral_weighted_factorialAtomPolynomial (μ n) W X k m hn).symm
  have hL : Tendsto L atTop (𝓝 (c * (Real.exp (-r) * r ^ k / (k.factorial : ℝ)))) :=
    (tendsto_factorialAtomPolynomial_poisson k r).const_mul c
  apply tendsto_of_bonferroni_limits
    (lower := fun m => P (2 * m + 1)) (upper := fun m => P (2 * m))
    (lowerLimit := fun m => L (2 * m + 1)) (upperLimit := fun m => L (2 * m))
    _ (fun m => hP _) (fun m => hP _) _ _
  · intro m
    filter_upwards [hfinite (2 * m + 1), hfinite (2 * m), hint 0] with n ho he hzero
    have hiW : Integrable W (μ n) := by simpa using hzero
    have hiA : Integrable (fun ω => if X ω = k then W ω else 0) (μ n) := by
      apply (hiW.indicator (Set.to_countable {ω | X ω = k}).measurableSet).congr
      filter_upwards [] with ω
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hio := integrable_weighted_factorialAtomPolynomial (μ n) W X k (2 * m + 1) ho
    have hie := integrable_weighted_factorialAtomPolynomial (μ n) W X k (2 * m) he
    constructor
    · apply integral_mono hio hiA
      intro ω
      have hb := mul_le_mul_of_nonneg_left (factorialAtomPolynomial_bonferroni k m (X ω)).1 (hW ω)
      simpa only [mul_ite, mul_one, mul_zero] using hb
    · apply integral_mono hiA hie
      intro ω
      have hb := mul_le_mul_of_nonneg_left (factorialAtomPolynomial_bonferroni k m (X ω)).2 (hW ω)
      simpa only [mul_ite, mul_one, mul_zero] using hb
  · exact hL.comp (tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
  · exact hL.comp (tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)

/-- A finite limiting extended expectation supplies both eventual
integrability and convergence of the corresponding real integrals. -/
lemma real_integrals_of_nat_moment_limit
    {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : ℕ → Measure Ω) (F : Ω → ℕ) (c : ℝ≥0)
    (h : Tendsto (fun n => ∫⁻ ω, (F ω : ℝ≥0∞) ∂μ n) atTop (𝓝 (c : ℝ≥0∞))) :
    (∀ᶠ n in atTop, Integrable (fun ω => (F ω : ℝ)) (μ n)) ∧
      Tendsto (fun n => ∫ ω, (F ω : ℝ) ∂μ n) atTop (𝓝 (c : ℝ)) := by
  have hm : Measurable (fun ω => (F ω : ℝ≥0∞)) := measurable_of_countable _
  constructor
  · filter_upwards [h.eventually (eventually_lt_nhds ENNReal.coe_lt_top)] with n hn
    simpa using integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn.ne
  · have ht := (ENNReal.tendsto_toReal ENNReal.coe_ne_top).comp h
    have he (n : ℕ) : (∫⁻ ω, (F ω : ℝ≥0∞) ∂μ n).toReal = ∫ ω, (F ω : ℝ) ∂μ n := by
      simpa using (integral_toReal hm.aemeasurable
        (Eventually.of_forall fun ω => (by simp : (F ω : ℝ≥0∞) < ∞))).symm
    simpa only [Function.comp_def, he, ENNReal.coe_toReal] using ht

/-- Extended-expectation form of weighted factorial-moment inversion. The
finite limiting moments imply every integrability fact used in the proof. -/
theorem tendsto_weighted_atom_lintegral_of_factorialMoments
    {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : ℕ → Measure Ω) (W X : Ω → ℕ) (c r : ℝ≥0)
    (hmom : ∀ m, Tendsto
      (fun n => ∫⁻ ω, ((W ω * (X ω).descFactorial m : ℕ) : ℝ≥0∞) ∂μ n)
      atTop (𝓝 ((c : ℝ≥0∞) * (r : ℝ≥0∞) ^ m))) (k : ℕ) :
    Tendsto (fun n => ∫⁻ ω, ((if X ω = k then W ω else 0 : ℕ) : ℝ≥0∞) ∂μ n)
      atTop (𝓝 ((c : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)))) := by
  have hreal (m : ℕ) := real_integrals_of_nat_moment_limit μ
    (fun ω => W ω * (X ω).descFactorial m) (c * r ^ m)
    (by simpa only [ENNReal.coe_mul, ENNReal.coe_pow] using hmom m)
  have hi (m : ℕ) : ∀ᶠ n in atTop,
      Integrable (fun ω => (W ω : ℝ) * ((X ω).descFactorial m : ℝ)) (μ n) := by
    simpa only [Nat.cast_mul] using (hreal m).1
  have hr (m : ℕ) : Tendsto
      (fun n => ∫ ω, (W ω : ℝ) * ((X ω).descFactorial m : ℝ) ∂μ n)
      atTop (𝓝 ((c : ℝ) * (r : ℝ) ^ m)) := by
    simpa only [Nat.cast_mul, NNReal.coe_mul, NNReal.coe_pow] using (hreal m).2
  have ha := tendsto_weighted_atom_integral_of_factorialMoments μ
    (fun ω => (W ω : ℝ)) X c r (fun _ => Nat.cast_nonneg _) hi hr k
  have ho := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal] at ho
  apply ho.congr'
  filter_upwards [hi 0] with n hn
  have hiW : Integrable (fun ω => (W ω : ℝ)) (μ n) := by simpa using hn
  have hiA : Integrable (fun ω => ((if X ω = k then W ω else 0 : ℕ) : ℝ)) (μ n) := by
    apply hiW.mono' (measurable_of_countable _).aestronglyMeasurable
    filter_upwards [] with ω
    by_cases h : X ω = k <;> simp [h]
  have he := lintegral_coe_eq_integral
    (fun ω => ((if X ω = k then W ω else 0 : ℕ) : ℝ≥0)) hiA
  simpa only [Function.comp_def, apply_ite, Nat.cast_zero, ENNReal.coe_natCast,
    NNReal.coe_natCast, NNReal.coe_zero, ENNReal.coe_zero] using he.symm

end WP.Probability
