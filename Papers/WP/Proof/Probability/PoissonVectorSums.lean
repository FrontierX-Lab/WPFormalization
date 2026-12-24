import Papers.WP.Proof.Probability.PoissonSplitting

/-! Finite independent sums of vectors with independent Poisson coordinates. -/
noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal Classical

lemma countCharacter_fintype_sum {ι : Type*} [Fintype ι] {d : ℕ}
    (t : Fin d → ℝ) (x : ι → Fin d → ℕ) :
    countCharacter t (∑ n, x n) = ∏ n, countCharacter t (x n) := by
  have haux (s : Finset ι) : countCharacter t (∑ n ∈ s, x n) =
      ∏ n ∈ s, countCharacter t (x n) := by
    induction s using Finset.induction_on with
    | empty => simp [countCharacter_zero]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.prod_insert ha, countCharacter_add, ih]
  exact haux Finset.univ

/-- The coordinatewise sum under the canonical product law has the summed
Poisson rate vector. The indexing type may be empty. -/
theorem productPoissonMeasure_map_sum {ι : Type*} [Fintype ι] {d : ℕ}
    (rates : ι → Fin d → ℝ≥0) :
    (Measure.pi (fun n => productPoissonMeasure (rates n))).map (fun x => ∑ n, x n) =
      productPoissonMeasure (fun i => ∑ n, rates n i) := by
  apply measure_eq_of_countCharacter_integrals
  intro t
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [countCharacter_fintype_sum]
  rw [integral_fintype_prod_eq_prod (fun _ x => countCharacter t x)]
  simp_rw [productPoissonMeasure_integral_countCharacter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.exp_sum]
  congr 1
  simp only [NNReal.coe_sum, Complex.ofReal_sum, Finset.sum_mul]

/-- Independent random vectors whose coordinates have the product Poisson
law add to a vector with the product Poisson law at the summed rates. -/
theorem iIndepFun_hasLaw_sum_productPoisson
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ι → Ω → Fin d → ℕ)
    (rates : ι → Fin d → ℝ≥0) (hind : iIndepFun Y μ)
    (hLaw : ∀ n, HasLaw (Y n) (productPoissonMeasure (rates n)) μ) :
    HasLaw (fun ω i => ∑ n, Y n ω i)
      (productPoissonMeasure (fun i => ∑ n, rates n i)) μ := by
  have hjoint : HasLaw (fun ω n => Y n ω)
      (Measure.pi (fun n => productPoissonMeasure (rates n))) μ := by
    constructor
    · exact AEMeasurable.of_eval (fun n => (hLaw n).aemeasurable)
    · rw [hind.map_fun_eq_pi_map (fun n => (hLaw n).aemeasurable)]
      simp only [(hLaw _).map_eq]
  have hsum : HasLaw (fun x : ι → Fin d → ℕ => ∑ n, x n)
      (productPoissonMeasure (fun i => ∑ n, rates n i))
      (Measure.pi (fun n => productPoissonMeasure (rates n))) :=
    ⟨(measurable_of_countable _).aemeasurable, productPoissonMeasure_map_sum rates⟩
  convert hsum.fun_comp hjoint using 1
  funext ω i
  simp only [Finset.sum_apply]

end WP.Probability

