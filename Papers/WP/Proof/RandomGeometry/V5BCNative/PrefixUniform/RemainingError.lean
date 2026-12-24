import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixUniform.WeightedError
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.FullPrefixLaw

/-! Measurability of the literal coefficients and of a whole-prefix-dependent
remaining-index relative error. No new coefficient model or limit field. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.NativePrefixUniform
open Common Common.Followup CompactCoefficient

theorem measurable_treeCoefficient (N : ℕ) : Measurable (treeCoefficient N) := by
  unfold treeCoefficient
  apply Measurable.tsum
  intro s
  by_cases hs : s.numLeaves=N
  · simp only [ite_eq_left hs]
    exact (Measure.measurable_coe MeasurableSet.univ).comp (measurable_cellMeasure s)
  · simp only [ite_eq_right hs]
    exact measurable_const

theorem measurable_normalizedTreeCoefficient (N : ℕ) : Measurable (normalizedTreeCoefficient N) := by
  unfold normalizedTreeCoefficient
  exact (measurable_const.mul (measurable_treeCoefficient N).ennreal_toReal).div
    ((measurable_H.mul_const coefficientConstant).mul_const _)

theorem measurable_normalizedTreeCoefficient_joint :
    Measurable (fun q : ℕ×ℝ => normalizedTreeCoefficient q.1 q.2) :=
  measurable_from_prod_countable_right measurable_normalizedTreeCoefficient

def remainingError (θ : ℝ) (N h : ℕ) (p : PrefixData h) : ℝ :=
  |normalizedTreeCoefficient (N-prefixMass h p) (prefixTerminal θ h p)-1|

theorem measurable_remainingError (θ : ℝ) (N h : ℕ) : Measurable (remainingError θ N h) := by
  have hj : Measurable (fun p : PrefixData h => N-prefixMass h p) :=
    measurable_const.sub (measurable_prefixMass h)
  exact ((measurable_normalizedTreeCoefficient_joint.comp
    (hj.prodMk (measurable_prefixTerminal θ h))).sub_const 1).abs


theorem remaining_error_probability_bound : ∃ D : ℝ,0<D ∧
    ∀ η : ℝ,0<η → ∃ K : ℕ, ∀ h : ℕ, ∀ θ : SpineType, ∀ N : ℕ,2*K≤N →
      ∀ ε : ℝ,0<ε →
        prefixMeasure (h+1) θ.val {p | ε≤remainingError θ.val N (h+1) p}≤
          prefixMeasure (h+1) θ.val {p | (1/2:ℝ)*(N:ℝ)≤(prefixMass (h+1) p:ℝ)}+
            (ENNReal.ofReal η*(ENNReal.ofReal D*ENNReal.ofReal Real.pi))/ENNReal.ofReal ε := by
  obtain ⟨D,hD,hweight⟩ := weighted_random_index_error_bound
  refine ⟨D,hD,?_⟩
  intro η hη
  obtain ⟨K,hK⟩ := hweight η hη
  refine ⟨K,?_⟩
  intro h θ N hN ε hε
  let j : PrefixData (h+1)→ℕ := fun p => N-prefixMass (h+1) p
  let f : PrefixData (h+1)→ℝ≥0∞ := {p | K≤j p}.indicator
    (fun p => ENNReal.ofReal (remainingError θ.val N (h+1) p))
  have hj : Measurable j := measurable_const.sub (measurable_prefixMass (h+1))
  have hf : Measurable f := (measurable_remainingError θ.val N (h+1)).ennreal_ofReal.indicator
    (measurableSet_le measurable_const hj)
  have hint : (∫⁻ p,f p ∂prefixMeasure (h+1) θ.val)≤
      ENNReal.ofReal η*(ENNReal.ofReal D*ENNReal.ofReal Real.pi) := hK h θ j
  have hsub : {p : PrefixData (h+1) | ε≤remainingError θ.val N (h+1) p}⊆
      {p | (1/2:ℝ)*(N:ℝ)≤(prefixMass (h+1) p:ℝ)} ∪ {p | ENNReal.ofReal ε≤f p} := by
    intro p hp
    by_cases hm : (1/2:ℝ)*(N:ℝ)≤(prefixMass (h+1) p:ℝ)
    · exact Or.inl hm
    · right
      have hmR : 2*(prefixMass (h+1) p:ℝ)<(N:ℝ) := by linarith
      have hmN : 2*prefixMass (h+1) p<N := by exact_mod_cast hmR
      have hgood : K≤j p := by dsimp [j]; omega
      change ENNReal.ofReal ε≤{p | K≤j p}.indicator
        (fun p => ENNReal.ofReal (remainingError θ.val N (h+1) p)) p
      rw [indicator_of_mem (show p∈{p | K≤j p} from hgood)]
      exact ENNReal.ofReal_le_ofReal hp
  calc
    _ ≤ prefixMeasure (h+1) θ.val
        ({p | (1/2:ℝ)*(N:ℝ)≤(prefixMass (h+1) p:ℝ)} ∪ {p | ENNReal.ofReal ε≤f p}) := measure_mono hsub
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl
      ((meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top).trans
        (ENNReal.div_le_div_right hint _)))

end WP.V5.Brownian.BC.NativePrefixUniform
