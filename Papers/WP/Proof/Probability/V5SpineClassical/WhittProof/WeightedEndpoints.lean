import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.OptionalBracketTail

/-! Weighted endpoint values and their actual optional bracket. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Filter Set Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
  {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)

def weightedRow (M : ℕ → Ω → ℝ) (w : ℕ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range k, w i*rowIncrement M i ω

lemma weightedRow_zero (M : ℕ → Ω → ℝ) (w : ℕ → ℝ) (ω : Ω) : weightedRow M w 0 ω=0 := by
  simp [weightedRow]

lemma weightedRow_increment (M : ℕ → Ω → ℝ) (w : ℕ → ℝ) (i : ℕ) (ω : Ω) :
    rowIncrement (weightedRow M w) i ω = w i*rowIncrement M i ω := by
  simp only [rowIncrement,weightedRow,sum_range_succ,add_sub_cancel_left]

include hM in
theorem martingale_weightedRow (w : ℕ → ℝ) : Martingale (weightedRow M w) ℱ μ := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro k
    have he : weightedRow M w k = ∑ i ∈ range k,(fun ω => w i*rowIncrement M i ω) := by
      funext ω
      simp only [weightedRow,Finset.sum_apply]
    rw [he]
    apply Finset.stronglyMeasurable_sum
    intro i hi
    have hi₁ : i+1 ≤ k := mem_range.mp hi
    have hi₂ : i ≤ k := (Nat.le_succ _).trans hi₁
    have hInc := (hM.stronglyAdapted.stronglyMeasurable_le hi₁).sub
      (hM.stronglyAdapted.stronglyMeasurable_le hi₂)
    exact hInc.const_mul _
  · intro k
    apply integrable_finsetSum
    intro i _
    exact ((hM.integrable (i+1)).sub (hM.integrable i)).const_mul _
  · intro i
    have he : weightedRow M w (i+1)-weightedRow M w i =
        (w i) • rowIncrement M i := by
      funext ω
      exact weightedRow_increment M w i ω
    rw [he]
    apply (condExp_smul (w i) (rowIncrement M i) (ℱ i)).trans
    simpa only [smul_zero] using (rowIncrement_condExp_zero hM i).const_smul (w i)

variable {ι : Type*} [Fintype ι]

def endpointWeights (K : ι → ℕ) (a : ι → ℝ) (i : ℕ) : ℝ :=
  ∑ j, if i < K j then a j else 0

lemma abs_endpointWeights_le (K : ι → ℕ) (a : ι → ℝ) (i : ℕ) :
    |endpointWeights K a i| ≤ ∑ j, |a j| := by
  unfold endpointWeights
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  split_ifs
  · exact le_rfl
  · simp only [abs_zero]; exact abs_nonneg _

lemma weightedRow_endpoints_readout (M : ℕ → Ω → ℝ) (K : ι → ℕ) (a : ι → ℝ) (N : ℕ)
    (hK : ∀ j, K j ≤ N) (ω : Ω) (h₀ : M 0 ω = 0) :
    weightedRow M (endpointWeights K a) N ω = ∑ j,a j*M (K j) ω := by
  unfold weightedRow endpointWeights
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have he (i : ℕ) : (if i < K j then a j else 0)*rowIncrement M i ω =
      if i < K j then a j*rowIncrement M i ω else 0 := by split_ifs <;> simp
  simp only [he,sum_range_prefix_indicator _ N (K j) (hK j),← mul_sum]
  have hh := sum_range_sub (fun i => M i ω) (K j)
  rw [h₀,sub_zero] at hh
  rw [show (∑ i ∈ range (K j), rowIncrement M i ω) = M (K j) ω from hh]

lemma weightedRow_endpoints_optional_bracket (M : ℕ → Ω → ℝ) (K : ι → ℕ) (a : ι → ℝ)
    (N : ℕ) (hK : ∀ j, K j ≤ N) (ω : Ω) :
    rowOptionalBracket (weightedRow M (endpointWeights K a)) N ω =
      ∑ j,∑ k, a j*a k*rowOptionalBracket M (min (K j) (K k)) ω := by
  unfold rowOptionalBracket
  have hw (i : ℕ) : (endpointWeights K a i)^2 =
      (∑ j, if i < K j then a j else 0)*(∑ k, if i < K k then a k else 0) := pow_two _
  simp only [weightedRow_increment,mul_pow,hw]
  have h (i : ℕ) (j k : ι) : (if i < K j then a j else 0)*(if i < K k then a k else 0)*
      (rowIncrement M i ω)^2 =
        if i < min (K j) (K k) then a j*a k*(rowIncrement M i ω)^2 else 0 := by
    simp only [lt_min_iff]
    split_ifs <;> simp_all
  have he (i : ℕ) :
      ((∑ j, if i < K j then a j else 0)*(∑ k, if i < K k then a k else 0))*
        (rowIncrement M i ω)^2 =
      ∑ j,∑ k, if i < min (K j) (K k) then a j*a k*(rowIncrement M i ω)^2 else 0 := by
    rw [sum_mul_sum]
    simp only [sum_mul,h]
  -- Reassociate the finite deterministic coefficient sums before removing the prefixes.
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_range_prefix_indicator _ _ _ ((min_le_left _ _).trans (hK j)),← mul_sum]

end WP.Probability.SpineClassical
