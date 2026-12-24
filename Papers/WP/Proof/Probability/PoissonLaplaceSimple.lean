import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The Poisson Laplace functional for actual finite window combinations and
compactly supported simple functions. -/
noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal Classical

lemma poissonMeasure_integral_real_pow (r : ℝ≥0) (z : ℝ) :
    (∫ n, z ^ n ∂poissonMeasure r) = Real.exp ((r : ℝ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  calc
    ∑' n, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • z ^ n =
        Real.exp (-(r : ℝ)) * ∑' n, ((r : ℝ) * z) ^ n / (n.factorial : ℝ) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [smul_eq_mul, mul_pow]
      ring
    _ = Real.exp ((r : ℝ) * (z - 1)) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * z)).tsum_eq,
        ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring

lemma poissonMeasure_integral_exp_neg_mul (r : ℝ≥0) (a : ℝ) :
    (∫ n, Real.exp (-(a * (n : ℝ))) ∂poissonMeasure r) =
      Real.exp (-((r : ℝ) * (1 - Real.exp (-a)))) := by
  have he (n : ℕ) : Real.exp (-(a * (n : ℝ))) = Real.exp (-a) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  rw [poissonMeasure_integral_real_pow]
  congr 1
  ring

lemma productPoissonMeasure_integral_exp_neg_sum {d : ℕ}
    (rates : Fin d → ℝ≥0) (a : Fin d → ℝ) :
    (∫ z, Real.exp (-(∑ i, a i * (z i : ℝ))) ∂productPoissonMeasure rates) =
      Real.exp (-(∑ i, (rates i : ℝ) * (1 - Real.exp (-a i)))) := by
  unfold productPoissonMeasure
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (n : ℕ) => Real.exp (-(a i * (n : ℝ))))]
  simp_rw [poissonMeasure_integral_exp_neg_mul]

/-- The exact finite-dimensional PPP Laplace identity. Real coefficients may
have either sign, and zero rates and empty families are included. -/
theorem poissonPointProcess_laplace_windows
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    {d : ℕ} (B : Fin d → RelCompactBorelWindow E) (hB : DisjointWindows E B)
    (a : Fin d → ℝ) :
    (∫ ξ, Real.exp (-(∑ i, a i * (ξ.count E (B i) : ℝ))) ∂(Q : Measure (PointMeasure E))) =
      Real.exp (-(∑ i, (windowRates E ν B i : ℝ) * (1 - Real.exp (-a i)))) := by
  have h := (hQ d B hB).integral_comp
    (measurable_of_countable (fun z : Fin d → ℕ => Real.exp (-(∑ i, a i * (z i : ℝ))))).aestronglyMeasurable
  change (∫ ξ, Real.exp (-(∑ i, a i * (ξ.count E (B i) : ℝ))) ∂(Q : Measure (PointMeasure E))) = _ at h
  rw [h]
  exact productPoissonMeasure_integral_exp_neg_sum _ _

/-- A finite-type version convenient for the actual range of a simple function. -/
theorem poissonPointProcess_laplace_finite_windows
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    {ι : Type*} [Fintype ι] (B : ι → RelCompactBorelWindow E)
    (hB : Pairwise (fun i j => Disjoint (B i).carrier (B j).carrier)) (a : ι → ℝ) :
    (∫ ξ, Real.exp (-(∑ i, a i * (ξ.count E (B i) : ℝ))) ∂(Q : Measure (PointMeasure E))) =
      Real.exp (-(∑ i, (ν (B i).carrier).toReal * (1 - Real.exp (-a i)))) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hdisj : DisjointWindows E (fun i => B (e i)) := by
    intro i j hij
    exact hB (fun he => hij (e.injective he))
  have h := poissonPointProcess_laplace_windows ν Q hQ (fun i => B (e i)) hdisj (fun i => a (e i))
  have he₁ (ξ : PointMeasure E) :
      (∑ i, a (e i) * (ξ.count E (B (e i)) : ℝ)) =
        ∑ i : ι, a i * (ξ.count E (B i) : ℝ) :=
    e.sum_comp (fun i : ι => a i * (ξ.count E (B i) : ℝ))
  have he₂ : (∑ i, (ν (B (e i)).carrier).toReal * (1 - Real.exp (-a (e i)))) =
      ∑ i : ι, (ν (B i).carrier).toReal * (1 - Real.exp (-a i)) :=
    e.sum_comp (fun i : ι => (ν (B i).carrier).toReal * (1 - Real.exp (-a i)))
  change (∫ ξ, Real.exp (-(∑ i, a (e i) * (ξ.count E (B (e i)) : ℝ))) ∂(Q : Measure (PointMeasure E))) =
    Real.exp (-(∑ i, (ν (B (e i)).carrier).toReal * (1 - Real.exp (-a (e i))))) at h
  simpa only [he₁, he₂] using h


section SimpleFunctions

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]

/-- A simple-function level set restricted to the actual compact support
bound. In particular, the zero level is never treated as relatively compact
without this restriction. -/
def simpleFuncLevelWindow (f : SimpleFunc E ℝ) (K : Set E) (hK : IsCompact K) (v : f.range) :
    RelCompactBorelWindow E where
  carrier := (f ⁻¹' {v.val}) ∩ K
  measurableSet := (f.measurableSet_fiber v.val).inter hK.isClosed.measurableSet
  compactClosure := hK.of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_right hK.isClosed)

lemma simpleFuncLevelWindow_disjoint (f : SimpleFunc E ℝ) (K : Set E) (hK : IsCompact K) :
    Pairwise (fun i j : f.range => Disjoint
      (simpleFuncLevelWindow f K hK i).carrier (simpleFuncLevelWindow f K hK j).carrier) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hij
  exact Subtype.ext (hx.1.symm.trans hy.1)

lemma simpleFunc_comp_eq_sum_levelWindow (f : SimpleFunc E ℝ) (K : Set E) (hK : IsCompact K)
    (hsupp : Function.support (f : E → ℝ) ⊆ K) (F : ℝ → ℝ) (hF0 : F 0 = 0) (x : E) :
    F (f x) = ∑ v : f.range,
      (simpleFuncLevelWindow f K hK v).carrier.indicator (fun _ => F v.val) x := by
  by_cases hx : x ∈ K
  · let v₀ : f.range := ⟨f x, f.mem_range_self x⟩
    rw [Finset.sum_eq_single v₀]
    · simp [simpleFuncLevelWindow, v₀, hx]
    · intro v _ hv
      have hneq : f x ≠ v.val := by
        intro h
        apply hv
        exact Subtype.ext h.symm
      simp [simpleFuncLevelWindow, hneq]
    · simp
  · have hzero : f x = 0 := by
      by_contra hn
      exact hx (hsupp hn)
    simp [simpleFuncLevelWindow, hx, hzero, hF0]

/-- Exact integral decomposition into the compact level windows, valid for
any scalar function of the finite range that vanishes at zero. -/
lemma simpleFunc_comp_integral_levelWindow (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (f : SimpleFunc E ℝ) (K : Set E) (hK : IsCompact K)
    (hsupp : Function.support (f : E → ℝ) ⊆ K) (F : ℝ → ℝ) (hF0 : F 0 = 0) :
    (∫ x, F (f x) ∂μ) = ∑ v : f.range,
      (μ (simpleFuncLevelWindow f K hK v).carrier).toReal * F v.val := by
  have hi (v : f.range) : Integrable
      ((simpleFuncLevelWindow f K hK v).carrier.indicator (fun _ : E => F v.val)) μ := by
    apply IntegrableOn.integrable_indicator _ (simpleFuncLevelWindow f K hK v).measurableSet
    exact integrableOn_const ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
  simp_rw [simpleFunc_comp_eq_sum_levelWindow f K hK hsupp F hF0]
  rw [integral_finsetSum _ (fun v _ => hi v)]
  simp only [integral_indicator_const _ (simpleFuncLevelWindow f K hK _).measurableSet,
    Measure.real, smul_eq_mul]

/-- The Laplace functional of every compactly supported real simple
function. Nonnegativity is not needed for this finite-range identity. -/
theorem poissonPointProcess_laplace_simpleFunc
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (f : SimpleFunc E ℝ) (K : Set E) (hK : IsCompact K)
    (hsupp : Function.support (f : E → ℝ) ⊆ K) :
    (∫ ξ, Real.exp (-(∫ x, f x ∂ξ.toMeasure)) ∂(Q : Measure (PointMeasure E))) =
      Real.exp (-(∫ x, 1 - Real.exp (-f x) ∂ν)) := by
  let B : f.range → RelCompactBorelWindow E := simpleFuncLevelWindow f K hK
  have hξ (ξ : PointMeasure E) : (∫ x, f x ∂ξ.toMeasure) =
      ∑ v : f.range, v.val * (ξ.count E (B v) : ℝ) := by
    have h := simpleFunc_comp_integral_levelWindow ξ.toMeasure f K hK hsupp id rfl
    simpa only [id_eq, B, PointMeasure.count_spec, ENNReal.toReal_natCast, mul_comm] using h
  have hν := simpleFunc_comp_integral_levelWindow ν f K hK hsupp
    (fun t => 1 - Real.exp (-t)) (by simp)
  simp_rw [hξ]
  rw [poissonPointProcess_laplace_finite_windows ν Q hQ B
    (simpleFuncLevelWindow_disjoint f K hK) (fun v => v.val)]
  rw [hν]

end SimpleFunctions
end WP.Probability

