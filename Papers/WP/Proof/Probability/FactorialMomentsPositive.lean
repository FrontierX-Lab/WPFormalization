import Papers.WP.Proof.Probability.FactorialMomentsPositiveInversion
import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The factorial-moment criterion for Poisson limits, proved by weighted
Bonferroni inversion and convergence of atoms on a countable discrete space.
The final theorem retains varying source spaces and eventual hypotheses. -/

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

/-- Simultaneous factorial moments determine every weighted joint atom. -/
theorem tendsto_weighted_joint_atom_of_mixedFactorialMoments
    {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : ℕ → Measure Ω) {d : ℕ} (W : Ω → ℕ) (X : Ω → Fin d → ℕ)
    (c : ℝ≥0) (rates : Fin d → ℝ≥0)
    (hmom : ∀ α : Fin d → ℕ, Tendsto
      (fun n => ∫⁻ ω, ((W ω * ∏ i, (X ω i).descFactorial (α i) : ℕ) : ℝ≥0∞) ∂μ n)
      atTop (𝓝 ((c : ℝ≥0∞) * ∏ i, (rates i : ℝ≥0∞) ^ (α i))))
    (k : Fin d → ℕ) :
    Tendsto (fun n => ∫⁻ ω, ((if X ω = k then W ω else 0 : ℕ) : ℝ≥0∞) ∂μ n)
      atTop (𝓝 ((c : ℝ≥0∞) * ∏ i, poissonMeasure (rates i) {k i})) := by
  classical
  induction d generalizing W c with
  | zero =>
    simpa only [Fintype.prod_empty, mul_one, Subsingleton.elim (X _) k, ite_true]
      using hmom (fun i => Fin.elim0 i)
  | succ d ih =>
    let W' : Ω → ℕ := fun ω => if X ω 0 = k 0 then W ω else 0
    let X' : Ω → Fin d → ℕ := fun ω j => X ω j.succ
    let r' : Fin d → ℝ≥0 := fun j => rates j.succ
    let k' : Fin d → ℕ := fun j => k j.succ
    let p : ℝ≥0 := ⟨Real.exp (-(rates 0 : ℝ)) * (rates 0 : ℝ) ^ (k 0) /
      ((k 0).factorial : ℝ), by positivity⟩
    have hp : (p : ℝ≥0∞) = poissonMeasure (rates 0) {k 0} := by
      rw [poissonMeasure_singleton]
      change (p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ)
      simp
    have hm' : ∀ α : Fin d → ℕ, Tendsto
        (fun n => ∫⁻ ω, ((W' ω * ∏ i, (X' ω i).descFactorial (α i) : ℕ) : ℝ≥0∞) ∂μ n)
        atTop (𝓝 (((c * p : ℝ≥0) : ℝ≥0∞) * ∏ i, (r' i : ℝ≥0∞) ^ (α i))) := by
      intro α
      have hα (m : ℕ) : Tendsto
          (fun n => ∫⁻ ω, (((W ω * ∏ j, (X ω j.succ).descFactorial (α j)) *
            (X ω 0).descFactorial m : ℕ) : ℝ≥0∞) ∂μ n)
          atTop (𝓝 (((c * ∏ j, r' j ^ (α j) : ℝ≥0) : ℝ≥0∞) * (rates 0 : ℝ≥0∞) ^ m)) := by
        simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Nat.cast_mul, Nat.cast_prod, ENNReal.coe_mul, ENNReal.ofNNReal_finsetProd, ENNReal.coe_pow,
          mul_assoc, mul_left_comm, mul_comm, r'] using hmom (Fin.cons m α)
      have h := tendsto_weighted_atom_lintegral_of_factorialMoments μ
        (fun ω => W ω * ∏ j, (X ω j.succ).descFactorial (α j))
        (fun ω => X ω 0) (c * ∏ j, r' j ^ (α j)) (rates 0) hα (k 0)
      have hp' : ENNReal.ofReal (Real.exp (-(rates 0 : ℝ)) * (rates 0 : ℝ) ^ (k 0) /
          ((k 0).factorial : ℝ)) = (p : ℝ≥0∞) := by
        change ENNReal.ofReal (p : ℝ) = (p : ℝ≥0∞)
        simp
      rw [hp'] at h
      simpa only [W', X', ite_mul, zero_mul, ENNReal.coe_mul, ENNReal.ofNNReal_finsetProd,
        ENNReal.coe_pow, mul_assoc, mul_left_comm, mul_comm] using h
    have h := ih W' X' (c * p) r' hm' k'
    have he (ω : Ω) : X ω = k ↔ X ω 0 = k 0 ∧ X' ω = k' := by
      simp only [funext_iff, Fin.forall_fin_succ, X', k']
    have hi (ω : Ω) : (if X' ω = k' then W' ω else 0) =
        (if X ω = k then W ω else 0) := by
      simp only [he]
      dsimp [W']
      by_cases h0 : X ω 0 = k 0 <;> by_cases ht : X' ω = k' <;> simp [h0, ht]
    simpa only [hi, ENNReal.coe_mul, hp, Fin.prod_univ_succ, r', k', mul_assoc] using h


/-- On a countable discrete space, convergence of every atom implies weak
convergence of probability measures. -/
theorem lawConverges_of_discrete_atom_limits
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [DiscreteTopology E]
    [Countable E] [MeasurableSingletonClass E] [OpensMeasurableSpace E]
    (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    (Q : Measure E) [IsProbabilityMeasure Q]
    (hatom : ∀ x, Tendsto (fun n => μ n {x}) atTop (𝓝 (Q {x}))) :
    LawConverges μ (fun _ => id) Q id := by
  let P : ℕ → ProbabilityMeasure E := fun n => ⟨μ n, inferInstance⟩
  let R : ProbabilityMeasure E := ⟨Q, inferInstance⟩
  have hpi : IsPiSystem (Set.range (fun x : E => ({x} : Set E))) := by
    rintro s ⟨a, rfl⟩ t ⟨b, rfl⟩ ⟨x, hx, hy⟩
    simp only [mem_singleton_iff] at hx hy
    subst x
    subst b
    exact ⟨a, (inter_self _).symm⟩
  have ht : Tendsto P atTop (𝓝 R) := by
    apply hpi.tendsto_probabilityMeasure_of_tendsto_of_mem
    · rintro s ⟨x, rfl⟩
      exact measurableSet_singleton x
    · intro U hU x hx
      exact ⟨{x}, ⟨x, rfl⟩, (isOpen_discrete _).mem_nhds (by simp),
        singleton_subset_iff.mpr hx⟩
    · rintro s ⟨x, rfl⟩
      apply ENNReal.tendsto_coe.mp
      simpa [P, R] using hatom x
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht


/-- The factorial-moment criterion on the actual varying source spaces.
All rates may be zero; no exponential-integrability hypothesis is needed. -/
theorem factorial_moments_poisson_from_mixed_moments {d : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    (X : (n : ℕ) → Ω n → Fin d → ℕ)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hX : ∀ᶠ n in atTop, AEMeasurable (X n) (μ n))
    (rates : Fin d → ℝ≥0) (hmom : MixedFactorialMomentLimit μ X rates) :
    LawConverges μ X (productPoissonMeasure rates) id := by
  classical
  let P : ℕ → ProbabilityMeasure (Fin d → ℕ) := fun n =>
    if hp : IsProbabilityMeasure (μ n) then
      ⟨(μ n).map (X n), by have := hp; infer_instance⟩
    else ⟨Measure.dirac 0, inferInstance⟩
  have hP : ∀ᶠ n in atTop, (P n : Measure (Fin d → ℕ)) = (μ n).map (X n) := by
    filter_upwards [hprob] with n hn
    simp [P, hn]
  have hm : ∀ α : Fin d → ℕ, Tendsto
      (fun n => ∫⁻ z, ((1 * ∏ i, (z i).descFactorial (α i) : ℕ) : ℝ≥0∞) ∂(P n : Measure (Fin d → ℕ)))
      atTop (𝓝 ((1 : ℝ≥0∞) * ∏ i, (rates i : ℝ≥0∞) ^ (α i))) := by
    intro α
    simp only [one_mul]
    apply (hmom α).congr'
    filter_upwards [hP, hX] with n hn hx
    rw [hn, lintegral_map' (measurable_of_countable _).aemeasurable hx]
    simp only [Nat.cast_prod]
  have hatom (k : Fin d → ℕ) :
      Tendsto (fun n => (P n : Measure (Fin d → ℕ)) {k}) atTop
        (𝓝 (productPoissonMeasure rates {k})) := by
    have ht := tendsto_weighted_joint_atom_of_mixedFactorialMoments
      (fun n => (P n : Measure (Fin d → ℕ))) (fun _ => 1) id 1 rates hm k
    have he (n : ℕ) :
        (∫⁻ z, ((if id z = k then 1 else 0 : ℕ) : ℝ≥0∞) ∂(P n : Measure (Fin d → ℕ))) =
          (P n : Measure (Fin d → ℕ)) {k} := by
      convert lintegral_indicator_one (μ := (P n : Measure (Fin d → ℕ))) (measurableSet_singleton k) using 1
      congr 1
      funext z
      by_cases hz : z = k <;> simp [hz]
    simpa only [he, ENNReal.coe_one, one_mul, productPoissonMeasure, Measure.pi_singleton] using ht
  have hLaw := lawConverges_of_discrete_atom_limits
    (fun n => (P n : Measure (Fin d → ℕ))) (productPoissonMeasure rates) hatom
  intro f
  apply (hLaw f).congr'
  filter_upwards [hP, hX] with n hn hx
  simpa only [id_eq, hn] using integral_map hx f.continuous.aestronglyMeasurable

end WP.Probability
