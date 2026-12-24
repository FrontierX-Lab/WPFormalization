import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.BoundedExponential
import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.OptionalBracketTail

/-! An exponential maximal estimate on the actual finite martingale row. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter Finset

/-- The bounded martingale maximal estimate on an event with bounded observed
quadratic variation. The stopping index and the square sum are pathwise. -/
theorem bounded_increment_martingale_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (N : ℕ) (h₀ : ∀ ω, M 0 ω = 0)
    (θ r a b : ℝ) (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hScale : θ*r ≤ 1/2)
    (hD : ∀ i < N, ∀ ω, |rowIncrement M i ω| ≤ r) :
    Real.exp (θ*a-2*θ^2*b) * (μ {ω | rowOptionalBracket M N ω ≤ b ∧ ∃ k ≤ N, a ≤ M k ω}).toReal ≤ 1 := by
  classical
  let c := Real.exp (θ*a-2*θ^2*b)
  let q (i : ℕ) (ω : Ω) := optionalBracketExponential (fun k => M k ω)
    (fun k => rowIncrement M k ω) θ i
  let τ (ω : Ω) := stoppedEnergyFirstIndex N (fun k => a ≤ M k ω)
  let w (i : ℕ) := {ω | i < τ ω}.indicator (fun ω => θ*q i ω)
  let E : Set Ω := {ω | rowOptionalBracket M N ω ≤ b ∧ ∃ k ≤ N, a ≤ M k ω}
  have hV := rowOptionalBracket_measurable hM
  have hGoodAdapted (i : ℕ) : MeasurableSet[ℱ i] {ω | i < τ ω} := by
    letI : MeasurableSpace Ω := ℱ i
    by_cases hi : i < N
    · have he : {ω | i < τ ω} = ⋂ j : Fin (i+1), {ω | ¬ a ≤ M j ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq,Set.mem_iInter,τ,stoppedEnergyFirstIndex_gt,hi,true_and]
        exact ⟨fun h j => h j (by have := j.isLt; omega),fun h j hj => h ⟨j,by omega⟩⟩
      rw [he]
      exact MeasurableSet.iInter fun j =>
        (measurableSet_le measurable_const (hM.stronglyAdapted.stronglyMeasurable_le
          (show j.val ≤ i by have := j.isLt; omega)).measurable).compl
    · have he : {ω | i < τ ω} = ∅ := by
        ext ω
        simp [τ,stoppedEnergyFirstIndex_gt,hi]
      rw [he]
      exact MeasurableSet.empty
  have hW (i : ℕ) : StronglyMeasurable[ℱ i] (w i) := by
    have hq : Measurable[ℱ i] (q i) := by
      change Measurable[ℱ i] (fun ω => Real.exp (θ*M i ω-2*θ^2*rowOptionalBracket M i ω))
      exact ((hM.stronglyMeasurable i).measurable.const_mul θ |>.sub
        ((hV i i le_rfl).const_mul (2*θ^2))).exp
    unfold w
    exact ((hq.const_mul θ).indicator (hGoodAdapted i)).stronglyMeasurable
  have hWbound (i : ℕ) (hi : i < N) (ω : Ω) : |w i ω| ≤ θ*Real.exp (θ*(i:ℝ)*r) := by
    have hq : 0 < q i ω := Real.exp_pos _
    unfold w Set.indicator
    split_ifs with h
    · rw [abs_of_nonneg (mul_nonneg hθ hq.le)]
      exact mul_le_mul_of_nonneg_left (optional_bracket_exponential_le _ _ θ r i (h₀ ω)
        (fun k => by unfold rowIncrement; ring) hθ (fun j hj => hD j (hj.trans hi) ω)) hθ
    · rw [abs_zero]
      positivity
  let L (ω : Ω) := ∑ i ∈ range N,w i ω*rowIncrement M i ω
  have hIB (i : ℕ) (hi : i ∈ range N) := predictable_increment_mean_zero hM i (w i)
    (θ*Real.exp (θ*(i:ℝ)*r)) (hW i) (hWbound i (mem_range.mp hi))
  have hIntL : Integrable L μ := integrable_finsetSum _ fun i hi => (hIB i hi).1
  have hMean : ∫ ω,L ω ∂μ = 0 := by
    unfold L
    rw [integral_finsetSum _ (fun i hi => (hIB i hi).1)]
    exact sum_eq_zero fun i hi => (hIB i hi).2
  have hMeasE : MeasurableSet E := by
    have he : E = {ω | rowOptionalBracket M N ω ≤ b} ∩ ⋃ k : Fin (N+1), {ω | a ≤ M k ω} := by
      ext ω
      simp only [E,mem_ofPred_eq,mem_inter_iff,mem_iUnion]
      exact and_congr_right fun _ => ⟨fun ⟨k,hk,h⟩ => ⟨⟨k,by omega⟩,h⟩,
        fun ⟨k,h⟩ => ⟨k,by have := k.isLt; omega,h⟩⟩
    rw [he]
    apply (measurableSet_le ((hV N N le_rfl).mono (ℱ.le N) le_rfl) measurable_const).inter
    exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
      (((hM.stronglyMeasurable k.val).mono (ℱ.le k.val)).measurable)
  have hPoint (ω : Ω) : E.indicator (fun _ => c) ω ≤ 1+L ω := by
    have hτ : τ ω ≤ N := stoppedEnergyFirstIndex_le _ _
    have hθd (i : ℕ) (hi : i < N) : -(1/2:ℝ) ≤ θ*rowIncrement M i ω := by
      have hh := (abs_le.mp (hD i hi ω)).1
      nlinarith only [mul_le_mul_of_nonneg_left hh hθ,hScale]
    have hBound : q (τ ω) ω ≤ 1+L ω := by
      have hExp := stopped_optional_bracket_exponential_upper (fun k => M k ω)
        (fun k => rowIncrement M k ω) θ N (τ ω) hτ (h₀ ω) (fun k => by unfold rowIncrement; ring) hθd
      have he : L ω = ∑ i ∈ range N, if i < τ ω then θ*q i ω*rowIncrement M i ω else 0 := by
        unfold L
        apply sum_congr rfl
        intro i _
        by_cases hi : i < τ ω
        · have hmem : ω ∈ {ω | i < τ ω} := hi
          simp only [w,indicator_of_mem hmem,ite_eq_left hi]
        · have hmem : ω ∉ {ω | i < τ ω} := hi
          simp only [w,indicator_of_notMem hmem,ite_eq_right hi,zero_mul]
      rw [he]
      exact hExp
    apply le_trans _ hBound
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      exact stopped_exponential_crossing_bound (fun k => M k ω) (fun k => rowIncrement M k ω)
        N θ a b hθ h.1 h.2
    · rw [indicator_of_notMem h]
      exact (Real.exp_pos _).le
  have h := integral_mono ((integrable_const c).indicator hMeasE)
    ((integrable_const (1:ℝ)).add hIntL) hPoint
  rw [integral_indicator hMeasE,setIntegral_const,integral_add' (integrable_const 1) hIntL,hMean,
    integral_const] at h
  simpa only [c,E,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul,add_zero,
    mul_comm] using h

end WP.Probability.SpineClassical
