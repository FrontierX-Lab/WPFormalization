import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.ModelCountContinuity
import Papers.WP.Proof.Probability.NNRealWindowBasis
import Papers.WP.Proof.Probability.PointMeasureCountConvergence
import Papers.WP.Proof.Probability.LawConvergenceBadEvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Transfer of diffuse point-process limits through multiplicative count bounds. -/

noncomputable section
set_option autoImplicit false
universe u v

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal

namespace WP.V5.Stage1.PruningScoreLawTransfer

open WP.Probability WP.V5.Stage1.ActualPointProcessMatching

local notation "PM" => PointMeasure ℝ≥0
local notation "pc" => (fun (ξ : PM) (t : ℝ≥0) => PointMeasure.count ℝ≥0 ξ (nnrealPrefixWindow t))

private lemma prefix_vector_measurable {ι : Type v} [Finite ι] (t : ι → ℝ≥0) :
    Measurable (fun ξ : PM => fun i => pc ξ (t i)) :=
  Measurable.of_eval (fun i => pointMeasure_vague_count_measurable (nnrealPrefixWindow (t i)))

/-- The joint prefix law at thresholds with no fixed atoms in the limit. -/
theorem prefix_vector_law_of_point_law
    {ι : Type v} [Finite ι] {Ω : ℕ → Type u} [∀ j, MeasurableSpace (Ω j)]
    (μ : (j : ℕ) → Measure (Ω j)) (Y : (j : ℕ) → Ω j → PM)
    (hprob : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    (hY : ∀ᶠ j in atTop, AEMeasurable (Y j) (μ j))
    (Q : ProbabilityMeasure PM)
    (hQ : ∀ t : ℝ≥0, ∀ᵐ ξ ∂(Q : Measure PM), ξ.toMeasure {t} = 0)
    (hLaw : LawConverges μ Y Q id) (t : ι → ℝ≥0) :
    LawConverges μ (fun j ω i => pc (Y j ω) (t i)) Q (fun ξ i => pc ξ (t i)) := by
  let : MetrizableSpace PM := (pointMeasure_vague_metrizable_secondCountable ℝ≥0).1
  let : SecondCountableTopology PM := (pointMeasure_vague_metrizable_secondCountable ℝ≥0).2
  let : Fintype ι := Fintype.ofFinite ι
  apply lawConverges_comp_of_eventually_ae_continuous μ Y Q id
    (fun ξ i => pc ξ (t i)) hprob hY aemeasurable_id (prefix_vector_measurable t) ?_ hLaw
  filter_upwards [ae_all_iff.mpr (fun i => hQ (t i))] with ξ hξ
  exact continuousAt_pi.2 (fun i => prefix_count_continuousAt (t i) ξ (hξ i))

/-- At a null point the genuine prefix count is locally constant as a
function of the threshold, by outer regularity and integrality of counts. -/
private lemma prefix_count_eventually_eq (ξ : PM) (t : ℝ≥0) (ht : ξ.toMeasure {t} = 0) :
    ∀ᶠ s in 𝓝 t, pc ξ s = pc ξ t := by
  obtain ⟨U, hU, hUopen, hsmall⟩ := ({t} : Set ℝ≥0).exists_isOpen_lt_of_lt
    (μ := ξ.toMeasure) 1 (by rw [ht]; exact zero_lt_one)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen t (hU (mem_singleton t))
  have hlocal (l h : ℝ≥0) (hl : l ∈ Metric.ball t r) (hh : h ∈ Metric.ball t r)
      (hlh : l ≤ h) : pc ξ l = pc ξ h := by
    have hsub : Ioc l h ⊆ U := by
      intro x hx
      apply hball
      simp only [Metric.mem_ball, NNReal.dist_eq, abs_lt] at hl hh ⊢
      have h₁ : (l : ℝ) < x := hx.1
      have h₂ : (x : ℝ) ≤ h := hx.2
      exact ⟨by linarith only [h₁, hl.1], by linarith only [h₂, hh.2]⟩
    have hless : (ξ.count ℝ≥0 (nnrealIocWindow l h) : ℝ≥0∞) < 1 := by
      rw [← ξ.count_spec]
      exact (measure_mono hsub).trans_lt hsmall
    have hz : ξ.count ℝ≥0 (nnrealIocWindow l h) = 0 := by
      have hlt : ξ.count ℝ≥0 (nnrealIocWindow l h) < 1 := by exact_mod_cast hless
      omega
    have hmon := ξ.count_mono (nnrealPrefixWindow l) (nnrealPrefixWindow h) (Iic_subset_Iic.mpr hlh)
    rw [ξ.count_nnrealIoc] at hz
    change ξ.count ℝ≥0 (nnrealPrefixWindow l) = ξ.count ℝ≥0 (nnrealPrefixWindow h)
    omega
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  rcases le_total s t with hst | hts
  · exact hlocal s t hs (Metric.mem_ball_self hr) hst
  · exact (hlocal t s (Metric.mem_ball_self hr) hs hts).symm

private def thresholdPair {ι : Type v} (t : ι → ℝ≥0) (r : ℝ≥0) (ij : ι × Bool) :
    ℝ≥0 :=
  if ij.2 then (1 + r) * t ij.1 else (1 - r) * t ij.1

private def endpointMismatch {ι : Type v} [Finite ι] :
    BoundedContinuousFunction (ι × Bool → ℕ) ℝ := by
  classical
  exact BoundedContinuousFunction.mkOfBound
    ⟨fun z => if ∃ i, z (i, false) ≠ z (i, true) then 1 else 0,
      continuous_of_discreteTopology⟩ 1
    (by
      intro x y
      change dist (if ∃ i, x (i, false) ≠ x (i, true) then (1 : ℝ) else 0)
        (if ∃ i, y (i, false) ≠ y (i, true) then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num [Real.dist_eq])

private lemma endpointMismatch_nonneg {ι : Type v} [Finite ι] (z : ι × Bool → ℕ) :
    0 ≤ endpointMismatch z := by
  classical
  change 0 ≤ (if ∃ i, z (i, false) ≠ z (i, true) then (1 : ℝ) else 0)
  split_ifs <;> norm_num

private lemma endpointMismatch_eq_one {ι : Type v} [Finite ι] (z : ι × Bool → ℕ)
    (h : ∃ i, z (i, false) ≠ z (i, true)) : endpointMismatch z = 1 := by
  classical
  change (if ∃ i, z (i, false) ≠ z (i, true) then (1 : ℝ) else 0) = 1
  simp only [h, ite_true]

private lemma norm_endpointMismatch_le {ι : Type v} [Finite ι] (z : ι × Bool → ℕ) :
    ‖endpointMismatch z‖ ≤ 1 := by
  classical
  change ‖(if ∃ i, z (i, false) ≠ z (i, true) then (1 : ℝ) else 0)‖ ≤ 1
  split_ifs <;> norm_num

private def comparisonWidth (k : ℕ) : ℝ≥0 := ((k : ℝ≥0) + 2)⁻¹

private lemma comparisonWidth_positive (k : ℕ) : 0 < comparisonWidth k :=
  inv_pos.mpr (by positivity)

private lemma comparisonWidth_lt_one (k : ℕ) : comparisonWidth k < 1 := by
  unfold comparisonWidth
  exact (inv_lt_one₀ (by positivity)).mpr (by linarith [show 0 ≤ (k : ℝ≥0) from bot_le])

private lemma comparisonWidth_tendsto_zero : Tendsto comparisonWidth atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.1
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simp only [comparisonWidth, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_two, NNReal.coe_zero]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (2 : ℝ) hcast)

private lemma target_annulus_mismatch_tendsto_zero
    {ι : Type v} [Finite ι] (Q : ProbabilityMeasure PM)
    (hQ : ∀ t : ℝ≥0, ∀ᵐ ξ ∂(Q : Measure PM), ξ.toMeasure {t} = 0)
    (t : ι → ℝ≥0) :
    Tendsto (fun k => ∫ ξ, endpointMismatch (fun ij =>
      pc ξ (thresholdPair t (comparisonWidth k) ij)) ∂(Q : Measure PM)) atTop (𝓝 0) := by
  classical
  let f (k : ℕ) (ξ : PM) := endpointMismatch (fun ij =>
    pc ξ (thresholdPair t (comparisonWidth k) ij))
  have hf (k : ℕ) : Measurable (f k) :=
    endpointMismatch.continuous.measurable.comp (prefix_vector_measurable _)
  have hlim : ∀ᵐ ξ ∂(Q : Measure PM), Tendsto (fun k => f k ξ) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr (fun i => hQ (t i))] with ξ hξ
    have hstable (i : ι) : ∀ᶠ k in atTop,
        pc ξ (thresholdPair t (comparisonWidth k) (i, false)) =
          pc ξ (thresholdPair t (comparisonWidth k) (i, true)) := by
      have hlow : Tendsto (fun k => (1 - comparisonWidth k) * t i) atTop (𝓝 (t i)) := by
        apply NNReal.tendsto_coe.1
        have hcoe (k : ℕ) : ↑((1 - comparisonWidth k) * t i) =
            ((1 : ℝ) - ↑(comparisonWidth k)) * (t i : ℝ) := by
          rw [NNReal.coe_mul, NNReal.coe_sub (comparisonWidth_lt_one k).le, NNReal.coe_one]
        simp_rw [hcoe]
        have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
        have hti : Tendsto (fun _ : ℕ => (t i : ℝ)) atTop (𝓝 (t i : ℝ)) := tendsto_const_nhds
        simpa only [sub_zero, one_mul, NNReal.coe_zero] using
          (hone.sub (NNReal.tendsto_coe.2 comparisonWidth_tendsto_zero)).mul hti
      have hhigh : Tendsto (fun k => (1 + comparisonWidth k) * t i) atTop (𝓝 (t i)) := by
        have hone : Tendsto (fun _ : ℕ => (1 : ℝ≥0)) atTop (𝓝 1) := tendsto_const_nhds
        have hti : Tendsto (fun _ : ℕ => t i) atTop (𝓝 (t i)) := tendsto_const_nhds
        simpa only [add_zero, one_mul] using (hone.add comparisonWidth_tendsto_zero).mul hti
      have hconst := prefix_count_eventually_eq ξ (t i) (hξ i)
      filter_upwards [hlow.eventually hconst, hhigh.eventually hconst] with k hl hh
      simpa only [thresholdPair, Bool.false_eq_true, ite_false, ite_true] using hl.trans hh.symm
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_all.mpr hstable] with k hk
    have hn : ¬ ∃ i, pc ξ (thresholdPair t (comparisonWidth k) (i, false)) ≠
        pc ξ (thresholdPair t (comparisonWidth k) (i, true)) := by
      rintro ⟨i, hi⟩
      exact hi (hk i)
    change (0 : ℝ) = if ∃ i, _ then 1 else 0
    simp only [hn, ite_false]
  simpa only [integral_zero, f] using
    (tendsto_integral_of_dominated_convergence (f := fun _ : PM => (0 : ℝ)) (fun _ => 1)
      (fun k => (hf k).aestronglyMeasurable) (integrable_const 1)
      (fun k => Eventually.of_forall fun ξ => norm_endpointMismatch_le _) hlim)

/-- The joint, whole-window count comparison supplied by the pruning proof. -/
def MultiplicativePrefixSandwich {Ω : ℕ → Type u} [∀ j, MeasurableSpace (Ω j)]
    (μ : (j : ℕ) → Measure (Ω j)) (X Y : (j : ℕ) → Ω j → PM) : Prop :=
  ∀ W ζ : ℝ≥0, 0 < ζ → ζ < 1 →
    ∃ A : (j : ℕ) → Set (Ω j),
      (∀ᶠ j in atTop, MeasurableSet (A j)) ∧
      Tendsto (fun j => (μ j).real (A j)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ ω ∉ A j, ∀ t ≤ W,
        pc (Y j ω) ((1 - ζ) * t) ≤ pc (X j ω) t ∧
        pc (X j ω) t ≤ pc (Y j ω) ((1 + ζ) * t)

/-- A multiplicative prefix-count comparison transfers every finite joint
prefix law when the limiting point measure has no fixed atoms. -/
theorem lawConverges_prefix_vectors_of_multiplicative_sandwich
    {ι : Type v} [Finite ι] {Ω : ℕ → Type u} [∀ j, MeasurableSpace (Ω j)]
    (μ : (j : ℕ) → Measure (Ω j)) (X Y : (j : ℕ) → Ω j → PM)
    (hprob : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    (hX : ∀ᶠ j in atTop, AEMeasurable (X j) (μ j))
    (hY : ∀ᶠ j in atTop, AEMeasurable (Y j) (μ j))
    (Q : ProbabilityMeasure PM)
    (hQ : ∀ t : ℝ≥0, ∀ᵐ ξ ∂(Q : Measure PM), ξ.toMeasure {t} = 0)
    (hLaw : LawConverges μ Y Q id)
    (hSandwich : MultiplicativePrefixSandwich μ X Y) (t : ι → ℝ≥0) :
    LawConverges μ (fun j ω i => pc (X j ω) (t i)) Q (fun ξ i => pc ξ (t i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let W : ℝ≥0 := Finset.univ.sup t
  intro f
  let H (ξ : PM) (i : ι) := pc ξ (t i)
  let e (j : ℕ) := (∫ ω, f (H (X j ω)) ∂μ j) - (∫ ω, f (H (Y j ω)) ∂μ j)
  have hnorm : Tendsto (fun j => ‖e j‖) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨?_, ?_⟩
    · intro a ha
      exact Eventually.of_forall (fun j => ha.trans_le (norm_nonneg (e j)))
    · intro a ha
      have hlow := (target_annulus_mismatch_tendsto_zero Q hQ t).const_mul (2 * ‖f‖)
      simp only [mul_zero] at hlow
      obtain ⟨k, hk⟩ := (hlow.eventually_lt_const ha).exists
      let r := comparisonWidth k
      obtain ⟨A, hA, hBad, hCount⟩ := hSandwich W r
        (comparisonWidth_positive k) (comparisonWidth_lt_one k)
      let V (ξ : PM) (ij : ι × Bool) := pc ξ (thresholdPair t r ij)
      have hMd := (prefix_vector_law_of_point_law μ Y hprob hY Q hQ hLaw
        (thresholdPair t r)) endpointMismatch
      have hSum := (hBad.add hMd).const_mul (2 * ‖f‖)
      simp only [zero_add] at hSum
      have hSmall := hSum.eventually_lt_const hk
      filter_upwards [hprob, hX, hY, hA, hCount, hSmall] with j hj hXj hYj hAj hCj hSm
      let : IsProbabilityMeasure (μ j) := hj
      let s (ω : Ω j) := endpointMismatch (V (Y j ω))
      let b (ω : Ω j) := (A j).indicator (fun _ => (1 : ℝ)) ω
      have hpoint (ω : Ω j) :
          ‖f (H (X j ω)) - f (H (Y j ω))‖ ≤ (2 * ‖f‖) * (b ω + s ω) := by
        have hbase : ‖f (H (X j ω)) - f (H (Y j ω))‖ ≤ 2 * ‖f‖ :=
          (norm_sub_le _ _).trans (by
            have hx := f.norm_coe_le_norm (H (X j ω))
            have hy := f.norm_coe_le_norm (H (Y j ω))
            linarith only [hx, hy])
        by_cases hB : ω ∈ A j
        · apply hbase.trans
          rw [show b ω = 1 from indicator_of_mem hB _]
          exact le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (endpointMismatch_nonneg _))
        · rw [show b ω = 0 from indicator_of_notMem hB _, zero_add]
          by_cases hM : ∃ i, V (Y j ω) (i, false) ≠ V (Y j ω) (i, true)
          · have hsω : s ω = 1 := endpointMismatch_eq_one _ hM
            rw [hsω, mul_one]
            exact hbase
          · have hEq : H (X j ω) = H (Y j ω) := by
              funext i
              have htW : t i ≤ W := Finset.le_sup (Finset.mem_univ i)
              obtain ⟨hl, hh⟩ := hCj ω hB (t i) htW
              have heq : V (Y j ω) (i, false) = V (Y j ω) (i, true) := by
                by_contra ht
                exact hM ⟨i, ht⟩
              have hlo : (1 - r) * t i ≤ t i := by
                simpa only [one_mul] using
                  mul_le_mul_of_nonneg_right
                    (show 1 - r ≤ 1 from tsub_le_self) (show 0 ≤ t i from bot_le)
              have hhi : t i ≤ (1 + r) * t i := by
                simpa only [one_mul] using
                  mul_le_mul_of_nonneg_right
                    (le_add_of_nonneg_right (show 0 ≤ r from bot_le) : 1 ≤ 1 + r)
                    (show 0 ≤ t i from bot_le)
              have hYL := (Y j ω).count_mono
                (nnrealPrefixWindow ((1 - r) * t i)) (nnrealPrefixWindow (t i))
                (Iic_subset_Iic.mpr hlo)
              have hYH := (Y j ω).count_mono
                (nnrealPrefixWindow (t i)) (nnrealPrefixWindow ((1 + r) * t i))
                (Iic_subset_Iic.mpr hhi)
              simp only [V, thresholdPair, Bool.false_eq_true, ite_false, ite_true] at heq
              change pc (X j ω) (t i) = pc (Y j ω) (t i)
              exact le_antisymm (hh.trans (heq.symm.le.trans hYL))
                (hYH.trans (heq.symm.le.trans hl))
            rw [hEq, sub_self, norm_zero]
            exact mul_nonneg (by positivity) (endpointMismatch_nonneg _)
      have hXi := boundedContinuousFunction_integrable_comp (μ j) (fun ω => H (X j ω))
        ((prefix_vector_measurable t).comp_aemeasurable hXj) f
      have hYi := boundedContinuousFunction_integrable_comp (μ j) (fun ω => H (Y j ω))
        ((prefix_vector_measurable t).comp_aemeasurable hYj) f
      have hbi : Integrable b (μ j) := (integrable_const (1 : ℝ)).indicator hAj
      have hsi : Integrable s (μ j) :=
        boundedContinuousFunction_integrable_comp (μ j) (fun ω => V (Y j ω))
          ((prefix_vector_measurable (thresholdPair t r)).comp_aemeasurable hYj) endpointMismatch
      have hEstimate : ‖e j‖ ≤ 2 * ‖f‖ * ((μ j).real (A j) + ∫ ω, s ω ∂μ j) := by
        change ‖(∫ ω, f (H (X j ω)) ∂μ j) - (∫ ω, f (H (Y j ω)) ∂μ j)‖ ≤ _
        rw [← integral_sub hXi hYi]
        calc
          _ ≤ ∫ ω, ‖f (H (X j ω)) - f (H (Y j ω))‖ ∂μ j := norm_integral_le_integral_norm _
          _ ≤ ∫ ω, (2 * ‖f‖) * (b ω + s ω) ∂μ j :=
            integral_mono (hXi.sub hYi).norm ((hbi.add hsi).const_mul _) hpoint
          _ = _ := by
            rw [integral_const_mul, integral_add hbi hsi]
            congr 2
            exact integral_indicator_one hAj
      exact hEstimate.trans_lt hSm
  have he := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hv := (prefix_vector_law_of_point_law μ Y hprob hY Q hQ hLaw t) f
  simpa only [e, H, sub_add_cancel, zero_add] using he.add hv

private lemma count_eq_of_window_eq (ξ : PM)
    (U V : RelCompactBorelWindow ℝ≥0) (h : U.carrier = V.carrier) :
    ξ.count ℝ≥0 U = ξ.count ℝ≥0 V := by
  have he := congrArg ξ.toMeasure h
  rw [ξ.count_spec ℝ≥0 U, ξ.count_spec ℝ≥0 V] at he
  exact_mod_cast he

/-- Each rational window count is a function of its endpoint prefix counts,
including the windows that start below zero. -/
lemma rational_window_count_of_prefixes (ξ : PM) (a b : ℚ) :
    (if (b : ℝ) < 0 then 0 else
      if 0 ≤ (a : ℝ) then pc ξ (Real.toNNReal b) - pc ξ (Real.toNNReal a)
      else pc ξ (Real.toNNReal b)) =
      ξ.count ℝ≥0 (nnrealRationalWindow a b) := by
  by_cases hb : (b : ℝ) < 0
  · simp only [hb, ite_true]
    symm
    apply ξ.count_empty
    ext x
    simp only [mem_nnrealRationalWindow, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact (not_le_of_gt hb) (x.property.trans hx.2)
  · have hb0 : 0 ≤ (b : ℝ) := le_of_not_gt hb
    simp only [hb, ite_false]
    by_cases ha : 0 ≤ (a : ℝ)
    · simp only [ha, ite_true]
      rw [← ξ.count_nnrealIoc]
      apply count_eq_of_window_eq
      ext x
      change (Real.toNNReal (a : ℝ) < x ∧ x ≤ Real.toNNReal (b : ℝ)) ↔
        ((a : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ))
      rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ ha,
        Real.coe_toNNReal _ hb0]
    · simp only [ha, ite_false]
      apply count_eq_of_window_eq
      ext x
      change (x ≤ Real.toNNReal (b : ℝ)) ↔
        ((a : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ))
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb0]
      exact ⟨fun hx => ⟨(lt_of_not_ge ha).trans_le x.property, hx⟩, And.right⟩

/-- A multiplicative prefix-count comparison with vanishing exceptional
probability transfers a diffuse Poisson limit in the genuine vague topology. -/
theorem lawConverges_of_multiplicative_sandwich
    {Ω : ℕ → Type u} [∀ j, MeasurableSpace (Ω j)]
    (μ : (j : ℕ) → Measure (Ω j)) (X Y : (j : ℕ) → Ω j → PM)
    (hprob : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    (hX : ∀ᶠ j in atTop, AEMeasurable (X j) (μ j))
    (hY : ∀ᶠ j in atTop, AEMeasurable (Y j) (μ j))
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (Q : ProbabilityMeasure PM) (hQ : IsPoissonPointProcessLaw ℝ≥0 ν Q)
    (hLaw : LawConverges μ Y Q id)
    (hSandwich : MultiplicativePrefixSandwich μ X Y) :
    LawConverges μ X Q id := by
  classical
  apply pointMeasure_lawConverges_of_basis_counts μ X hprob hX ν _
    (nnrealRationalWindows_basis ν) Q
  intro d B hB
  have hex (i : Fin d) : ∃ ab : ℚ × ℚ, nnrealRationalWindow ab.1 ab.2 = B i := hB i
  choose ab hab using hex
  let t (ij : Fin d × Bool) : ℝ≥0 :=
    if ij.2 then Real.toNNReal (ab ij.1).2 else Real.toNNReal (ab ij.1).1
  let G (z : Fin d × Bool → ℕ) (i : Fin d) :=
    if ((ab i).2 : ℝ) < 0 then 0 else
      if 0 ≤ ((ab i).1 : ℝ) then z (i, true) - z (i, false) else z (i, true)
  have hprefix := lawConverges_prefix_vectors_of_multiplicative_sandwich μ X Y hprob hX hY Q
    (fun s => poisson_pointMeasure_no_atom_at ν Q hQ s (measure_singleton s)) hLaw hSandwich t
  have hmapped := lawConverges_continuous_map μ _ (Q : Measure PM) _ hprefix G
    continuous_of_discreteTopology
  have he (ξ : PM) : G (fun ij => pc ξ (t ij)) = windowCountVector ℝ≥0 B ξ := by
    funext i
    change G (fun ij => pc ξ (t ij)) i = ξ.count ℝ≥0 (B i)
    rw [← hab i]
    simpa only [G, t, ite_true, ite_false, Bool.false_eq_true] using
      rational_window_count_of_prefixes ξ (ab i).1 (ab i).2
  intro f
  simpa only [he] using hmapped f

end WP.V5.Stage1.PruningScoreLawTransfer
