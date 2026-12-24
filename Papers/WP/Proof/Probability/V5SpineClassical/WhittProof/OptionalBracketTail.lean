import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.StoppedEnergy
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! A finite-row maximal inequality using the optional bracket and an integrable jump bound. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
  {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)

def rowIncrement (M : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := M (i+1) ω-M i ω

def rowOptionalBracket (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range k,(rowIncrement M i ω)^2

include hM in
theorem rowOptionalBracket_measurable (k j : ℕ) (hkj : k ≤ j) :
    Measurable[ℱ j] (rowOptionalBracket M k) := by
  unfold rowOptionalBracket
  apply Finset.measurable_sum
  intro i hi
  have hlt := mem_range.mp hi
  have hsucc : i+1 ≤ j := by omega
  have hi₁ : i ≤ j := by omega
  exact ((hM.stronglyAdapted.stronglyMeasurable_le hsucc).measurable.sub
    (hM.stronglyAdapted.stronglyMeasurable_le hi₁).measurable).pow_const _

include hM in
theorem rowIncrement_condExp_zero (i : ℕ) : μ[rowIncrement M i | ℱ i] =ᵐ[μ] 0 := by
  have hSub := condExp_sub (hM.integrable (i+1)) (hM.integrable i) (ℱ i)
  have hThis := condExp_of_stronglyMeasurable (ℱ.le i) (hM.stronglyAdapted i) (hM.integrable i)
  have hNext := hM.condExp_ae_eq (show i ≤ i+1 by omega)
  change μ[(M (i+1)-M i) | ℱ i] =ᵐ[μ] 0
  filter_upwards [hSub,hNext] with ω hsub hnext
  rw [hsub]
  change μ[M (i+1) | ℱ i] ω-μ[M i | ℱ i] ω = 0
  rw [hnext,hThis,sub_self]

include hM in
theorem predictable_increment_condExp_zero (i : ℕ) (w : Ω → ℝ) (C : ℝ)
    (hw : StronglyMeasurable[ℱ i] w) (hBound : ∀ ω, |w ω| ≤ C) :
    μ[(w*rowIncrement M i) | ℱ i] =ᵐ[μ] 0 := by
  have hInc : Integrable (rowIncrement M i) μ := (hM.integrable _).sub (hM.integrable _)
  have hNorm : ∀ᵐ ω ∂μ, ‖w ω‖ ≤ C :=
    Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hBound ω)
  have hPull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le i) hw hInc C hNorm
  filter_upwards [hPull,rowIncrement_condExp_zero hM i] with ω hp hc
  simp only [hp,Pi.mul_apply,hc,Pi.zero_apply,mul_zero]

include hM in
theorem predictable_increment_mean_zero (i : ℕ) (w : Ω → ℝ) (C : ℝ)
    (hw : StronglyMeasurable[ℱ i] w) (hBound : ∀ ω, |w ω| ≤ C) :
    Integrable (fun ω => w ω*rowIncrement M i ω) μ ∧
      ∫ ω, w ω*rowIncrement M i ω ∂μ = 0 := by
  have hInc : Integrable (rowIncrement M i) μ := (hM.integrable _).sub (hM.integrable _)
  have hw' := hw.mono (ℱ.le i)
  have hNorm : ∀ᵐ ω ∂μ, ‖w ω‖ ≤ C :=
    Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hBound ω)
  refine ⟨hInc.bdd_mul hw'.aestronglyMeasurable hNorm,?_⟩
  rw [← integral_condExp (ℱ.le i)]
  change (∫ ω, μ[(w*rowIncrement M i) | ℱ i] ω ∂μ) = 0
  rw [integral_congr_ae (predictable_increment_condExp_zero hM i w C hw hBound)]
  simp only [Pi.zero_apply,integral_zero]

include hM in
/-- The optional bracket need only be small in probability. The final step
at the stopping index is controlled by the first moment of the maximum jump,
so no square-integrability assumption on the original row is needed. -/
theorem martingale_maximal_tail_of_optional_bracket (N : ℕ) (h₀ : ∀ ω, M 0 ω = 0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (J : Ω → ℝ) (hJ : Integrable J μ)
    (hJ₀ : ∀ ω, 0 ≤ J ω) (hd : ∀ i < N, ∀ ω, |M (i+1) ω-M i ω| ≤ J ω) :
    let c := (min a 1)*a-(min a 1)^2/2
    c*(μ {ω | (∑ i ∈ range N,(M (i+1) ω-M i ω)^2) ≤ b ∧
      ∃ k ≤ N, a ≤ |M k ω|}).toReal ≤ b/2+2*(∫ ω,J ω ∂μ) := by
  classical
  dsimp only
  let c := (min a 1)*a-(min a 1)^2/2
  let bad (ω : Ω) (k : ℕ) := a ≤ |M k ω| ∨ b < rowOptionalBracket M k ω
  let τ (ω : Ω) := stoppedEnergyFirstIndex N (bad ω)
  let w (i : ℕ) := {ω | i < τ ω}.indicator (fun ω => stoppedEnergySlope (M i ω))
  let E : Set Ω := {ω | rowOptionalBracket M N ω ≤ b ∧ ∃ k ≤ N, a ≤ |M k ω|}
  have hV := rowOptionalBracket_measurable hM
  have hGoodAdapted (i : ℕ) : MeasurableSet[ℱ i] {ω | i < τ ω} := by
    letI : MeasurableSpace Ω := ℱ i
    by_cases hi : i<N
    · have he : {ω | i < τ ω} = ⋂ j : Fin (i+1), {ω | ¬ bad ω j} := by
        ext ω
        simp only [Set.mem_ofPred_eq,Set.mem_iInter,τ,stoppedEnergyFirstIndex_gt,hi,true_and]
        exact ⟨fun h j => h j (by have := j.isLt; omega),fun h j hj => h ⟨j,by omega⟩⟩
      rw [he]
      apply MeasurableSet.iInter
      intro j
      have hj : j.val ≤ i := by have := j.isLt; omega
      apply MeasurableSet.compl
      exact (measurableSet_le measurable_const
        (hM.stronglyAdapted.stronglyMeasurable_le hj).measurable.abs).union
        (measurableSet_lt measurable_const (hV j i hj))
    · have he : {ω | i < τ ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq,mem_empty_iff_false,τ,stoppedEnergyFirstIndex_gt,hi,false_and]
      rw [he]
      exact MeasurableSet.empty
  have hw (i : ℕ) : StronglyMeasurable[ℱ i] (w i) := by
    apply Measurable.stronglyMeasurable
    unfold w
    exact (continuous_stoppedEnergySlope.measurable.comp (hM.stronglyAdapted i).measurable).indicator
      (hGoodAdapted i)
  have hW (i : ℕ) (ω : Ω) : |w i ω| ≤ 1 := by
    unfold w Set.indicator
    split_ifs
    · exact stoppedEnergySlope_bound _
    · simp
  have hMeasE : MeasurableSet E := by
    have he : E = {ω | rowOptionalBracket M N ω ≤ b} ∩
        ⋃ k : Fin (N+1), {ω | a ≤ |M k ω|} := by
      ext ω
      simp only [E,mem_ofPred_eq,mem_inter_iff,mem_iUnion]
      exact and_congr_right fun _ => ⟨fun ⟨k,hk,h⟩ => ⟨⟨k,by omega⟩,h⟩,
        fun ⟨k,h⟩ => ⟨k,by have := k.isLt; omega,h⟩⟩
    rw [he]
    apply (measurableSet_le ((rowOptionalBracket_measurable hM N N le_rfl).mono (ℱ.le N) le_rfl)
      measurable_const).inter
    exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const (((hM.stronglyMeasurable k.val).mono (ℱ.le k.val)).measurable.abs)
  let L (ω : Ω) := ∑ i ∈ range N,w i ω * rowIncrement M i ω
  have hIntL : Integrable L μ := integrable_finsetSum _ (fun i _ =>
    (predictable_increment_mean_zero hM i (w i) 1 (hw i) (hW i)).1)
  have hMean : ∫ ω,L ω ∂μ = 0 := by
    unfold L
    rw [integral_finsetSum _ (fun i _ => (predictable_increment_mean_zero hM i (w i) 1 (hw i) (hW i)).1)]
    exact sum_eq_zero fun i _ => (predictable_increment_mean_zero hM i (w i) 1 (hw i) (hW i)).2
  have hPoint (ω : Ω) : E.indicator (fun _ => c) ω ≤ L ω+b/2+2*J ω := by
    have hUp := stopped_energy_upper N (fun k => M k ω) (fun i => rowIncrement M i ω) (h₀ ω)
      (fun i => by unfold rowIncrement; ring) a b (J ω) hb (hJ₀ ω) (fun i hi => hd i hi ω)
    have he : L ω = ∑ i ∈ range N, if i < τ ω then stoppedEnergySlope (M i ω)*rowIncrement M i ω else 0 := by
      unfold L
      apply sum_congr rfl
      intro i _
      by_cases hi : i < τ ω
      · have hmem : ω ∈ {ω | i < τ ω} := hi
        simp only [w,indicator_of_mem hmem,ite_eq_left hi]
      · have hmem : ω ∉ {ω | i < τ ω} := hi
        simp only [w,indicator_of_notMem hmem,ite_eq_right hi,zero_mul]
    have hUp' : stoppedEnergy (M (τ ω) ω) ≤ L ω+b/2+2*J ω := by
      rw [he]
      exact hUp
    apply le_trans _ hUp'
    by_cases h : ω∈E
    · rw [indicator_of_mem h]
      apply stoppedEnergy_ge_at_crossing _ _ ha
      exact stopped_energy_crossing N (fun k => M k ω) (fun i => rowIncrement M i ω)
        a b h.1 h.2
    · rw [indicator_of_notMem h]
      exact stoppedEnergy_nonneg _
  have hInt : Integrable (fun ω => L ω+b/2+2*J ω) μ :=
    (hIntL.add (integrable_const _)).add (hJ.const_mul _)
  have h := integral_mono ((integrable_const c).indicator hMeasE) hInt hPoint
  have hPart : Integrable (fun ω => L ω + b/2) μ := hIntL.add (integrable_const (b/2))
  rw [integral_indicator hMeasE,setIntegral_const,integral_add hPart (hJ.const_mul 2),
    integral_add hIntL (integrable_const (b/2)),hMean,integral_const_mul,integral_const] at h
  simpa only [E,rowOptionalBracket,rowIncrement,measureReal_def,smul_eq_mul,measure_univ,ENNReal.toReal_one,one_mul,zero_add,
    c,mul_comm] using h

end WP.Probability.SpineClassical
