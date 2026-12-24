import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.OptionalBracketTail

/-! Recenter small increments up to the first large jump, controlling the
position and observed square sum on the original probability space. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Filter Set Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
  {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)

private def smallJumpHistory (M : ℕ → Ω → ℝ) (r : ℝ) (i : ℕ) : Set Ω :=
  ⋂ j : Fin i, {ω | |rowIncrement M j ω| ≤ r}

private lemma mem_smallJumpHistory (M : ℕ → Ω → ℝ) (r : ℝ) (i : ℕ) (ω : Ω) :
    ω ∈ smallJumpHistory M r i ↔ ∀ j < i, |rowIncrement M j ω| ≤ r := by
  simp only [smallJumpHistory,mem_iInter,mem_ofPred_eq]
  exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j j.isLt⟩

include hM in
private lemma smallJumpHistory_measurable (r : ℝ) (i : ℕ) :
    MeasurableSet[ℱ i] (smallJumpHistory M r i) := by
  unfold smallJumpHistory
  apply MeasurableSet.iInter
  intro j
  have hj : j.val+1 ≤ i := j.isLt
  have hj' : j.val ≤ i := (Nat.le_succ _).trans hj
  have hd := (hM.stronglyAdapted.stronglyMeasurable_le hj).measurable.sub
    (hM.stronglyAdapted.stronglyMeasurable_le hj').measurable
  letI : MeasurableSpace Ω := ℱ i
  exact measurableSet_le hd.abs measurable_const

include hM in
private lemma rowIncrement_measurable (i : ℕ) : Measurable[ℱ (i+1)] (rowIncrement M i) :=
  (hM.stronglyMeasurable (i+1)).measurable.sub
    (hM.stronglyAdapted.stronglyMeasurable_le (Nat.le_succ i)).measurable

private def capSmallIncrement (M : ℕ → Ω → ℝ) (r : ℝ) (i : ℕ) : Ω → ℝ :=
  (smallJumpHistory M r i ∩ {ω | |rowIncrement M i ω| ≤ r}).indicator (rowIncrement M i)

private def removedLargeIncrement (M : ℕ → Ω → ℝ) (r : ℝ) (i : ℕ) : Ω → ℝ :=
  (smallJumpHistory M r i ∩ {ω | r < |rowIncrement M i ω|}).indicator (rowIncrement M i)

private lemma capSmallIncrement_bound (M : ℕ → Ω → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (i : ℕ) (ω : Ω) : |capSmallIncrement M r i ω| ≤ r := by
  classical
  unfold capSmallIncrement Set.indicator
  split_ifs with h
  · exact h.2
  · simpa only [abs_zero] using hr

include hM in
private lemma capSmallIncrement_measurable (r : ℝ) (i : ℕ) :
    Measurable[ℱ (i+1)] (capSmallIncrement M r i) := by
  unfold capSmallIncrement
  have hMeas := rowIncrement_measurable hM i
  have hHist := ℱ.mono (Nat.le_succ i) _ (smallJumpHistory_measurable hM r i)
  letI : MeasurableSpace Ω := ℱ (i+1)
  exact hMeas.indicator (hHist.inter (measurableSet_le hMeas.abs measurable_const))

include hM in
private lemma removedLargeIncrement_integrable (r : ℝ) (i : ℕ) :
    Integrable (removedLargeIncrement M r i) μ := by
  unfold removedLargeIncrement
  have hInc : Integrable (rowIncrement M i) μ := (hM.integrable _).sub (hM.integrable _)
  exact hInc.indicator ((ℱ.le i _ (smallJumpHistory_measurable hM r i)).inter
    (measurableSet_lt measurable_const
      ((rowIncrement_measurable hM i).mono (ℱ.le (i+1)) le_rfl).abs))

private lemma cap_add_removed (M : ℕ → Ω → ℝ) (r : ℝ) (i : ℕ) :
    capSmallIncrement M r i + removedLargeIncrement M r i =
      (smallJumpHistory M r i).indicator (fun _ => 1) * rowIncrement M i := by
  classical
  funext ω
  by_cases hHist : ω ∈ smallJumpHistory M r i
  · by_cases hSmall : |rowIncrement M i ω| ≤ r
    · simp [capSmallIncrement,removedLargeIncrement,hHist,hSmall,not_lt_of_ge hSmall]
    · simp [capSmallIncrement,removedLargeIncrement,hHist,hSmall,lt_of_not_ge hSmall]
  · simp [capSmallIncrement,removedLargeIncrement,hHist]

private lemma removedLargeIncrement_disjoint (M : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) :
    ∀ i j, removedLargeIncrement M r i ω ≠ 0 → removedLargeIncrement M r j ω ≠ 0 → i = j := by
  intro i j hi hj
  have hMem (k : ℕ) (hk : removedLargeIncrement M r k ω ≠ 0) :
      ω ∈ smallJumpHistory M r k ∧ r < |rowIncrement M k ω| := by
    by_contra hc
    apply hk
    have hnot : ω ∉ smallJumpHistory M r k ∩ {ω | r < |rowIncrement M k ω|} := hc
    simp only [removedLargeIncrement,indicator_of_notMem hnot]
  rcases lt_trichotomy i j with hl | he | hg
  · exact False.elim (not_lt_of_ge ((mem_smallJumpHistory M r j ω).mp (hMem j hj).1 i hl) (hMem i hi).2)
  · exact he
  · exact False.elim (not_lt_of_ge ((mem_smallJumpHistory M r i ω).mp (hMem i hi).1 j hg) (hMem j hj).2)

private lemma removedLargeIncrement_sum_bound (M : ℕ → Ω → ℝ) (r : ℝ) (N : ℕ) (ω : Ω)
    (J : ℝ) (hJ : 0 ≤ J) (hD : ∀ i < N, |rowIncrement M i ω| ≤ J) :
    ∑ i ∈ range N, |removedLargeIncrement M r i ω| ≤ J := by
  classical
  by_cases hx : ∃ i ∈ range N, removedLargeIncrement M r i ω ≠ 0
  · obtain ⟨i,hi,hnz⟩ := hx
    rw [sum_eq_single i]
    · unfold removedLargeIncrement Set.indicator
      split_ifs
      · exact hD i (mem_range.mp hi)
      · simpa only [abs_zero] using hJ
    · intro j _ hji
      have hzero : removedLargeIncrement M r j ω = 0 := by
        by_contra hj
        exact hji (removedLargeIncrement_disjoint M r ω j i hj hnz)
      simp only [hzero,abs_zero]
    · exact fun h => False.elim (h hi)
  · rw [sum_eq_zero]
    · exact hJ
    · intro i hi
      have hz : removedLargeIncrement M r i ω = 0 := by
        by_contra hc
        exact hx ⟨i,hi,hc⟩
      simp only [hz,abs_zero]

private def centeredDrift (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (μ : Measure Ω) (r : ℝ) (i : ℕ) (ω : Ω) : ℝ := max (-r) (min (μ[capSmallIncrement M r i | ℱ i] ω) r)

private lemma centeredDrift_bound (r : ℝ) (hr : 0 ≤ r) (i : ℕ) (ω : Ω) :
    |centeredDrift M ℱ μ r i ω| ≤ r := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

private lemma centeredDrift_stronglyMeasurable (r : ℝ) (i : ℕ) :
    StronglyMeasurable[ℱ i] (centeredDrift M ℱ μ r i) := by
  apply Measurable.stronglyMeasurable
  exact measurable_const.max (stronglyMeasurable_condExp.measurable.min measurable_const)

private lemma centeredDrift_ae_eq (r : ℝ) (hr : 0 ≤ r) (i : ℕ) :
    centeredDrift M ℱ μ r i =ᵐ[μ] μ[capSmallIncrement M r i | ℱ i] := by
  have hBound := ae_bdd_abs_condExp_of_ae_bdd_abs (μ := μ) (m := ℱ i)
    (Eventually.of_forall (capSmallIncrement_bound M r hr i))
  filter_upwards [hBound] with ω hω
  unfold centeredDrift
  exact max_eq_right (by rw [min_eq_left (abs_le.mp hω).2]; exact (abs_le.mp hω).1) |>.trans
    (min_eq_left (abs_le.mp hω).2)

include hM in
/-- The approximation preserves position and optional square sums on every
path whose maximum jump is below the threshold. The error is bounded by one
integrable variable whose expectation is no greater than the expected
original maximum jump. -/
theorem bounded_increment_martingale_approximation
    (N : ℕ) (h₀ : ∀ ω, M 0 ω = 0) (r : ℝ) (hr : 0 ≤ r) (J : Ω → ℝ)
    (hJ : Integrable J μ) (hJ₀ : ∀ ω, 0 ≤ J ω)
    (hJbound : ∀ i < N, ∀ ω, |rowIncrement M i ω| ≤ J ω) :
    ∃ (Y : ℕ → Ω → ℝ) (E : Ω → ℝ), Martingale Y ℱ μ ∧ (∀ ω, Y 0 ω = 0) ∧
      (∀ i ω, |rowIncrement Y i ω| ≤ 2*r) ∧ (∀ ω, 0 ≤ E ω) ∧
      Integrable E μ ∧ (∫ ω,E ω ∂μ) ≤ (∫ ω,J ω ∂μ) ∧
      ∀ ω, J ω ≤ r → ∀ k ≤ N,
        |Y k ω-M k ω| ≤ E ω ∧ |rowOptionalBracket Y k ω-rowOptionalBracket M k ω| ≤ 3*r*E ω := by
  classical
  let W i := capSmallIncrement M r i
  let R i := removedLargeIncrement M r i
  let C i := centeredDrift M ℱ μ r i
  let D (i : ℕ) (ω : Ω) := W i ω-C i ω
  let Y (k : ℕ) (ω : Ω) := ∑ i ∈ range k,D i ω
  let E (ω : Ω) := ∑ i ∈ range N,|C i ω|
  have hW (i : ℕ) : Integrable (W i) μ := Integrable.of_bound
    (((capSmallIncrement_measurable hM r i).mono (ℱ.le (i+1)) le_rfl).aestronglyMeasurable) r
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact capSmallIncrement_bound M r hr i ω)
  have hC (i : ℕ) : Integrable (C i) μ := integrable_condExp.congr (centeredDrift_ae_eq r hr i).symm
  have hD (i : ℕ) : Integrable (D i) μ := (hW i).sub (hC i)
  have hY (i : ℕ) : rowIncrement Y i = D i := by
    funext ω
    simp only [rowIncrement,Y,sum_range_succ,add_sub_cancel_left]
  have hCond (i : ℕ) : μ[D i | ℱ i] =ᵐ[μ] 0 := by
    have hsub := condExp_sub (hW i) (hC i) (ℱ i)
    have hFix := condExp_of_stronglyMeasurable (ℱ.le i) (centeredDrift_stronglyMeasurable r i) (hC i)
    filter_upwards [hsub,centeredDrift_ae_eq (M := M) (ℱ := ℱ) (μ := μ) r hr i] with ω hs hc
    change μ[(W i-C i) | ℱ i] ω = 0
    rw [hs]
    change μ[W i | ℱ i] ω-μ[C i | ℱ i] ω = 0
    rw [hFix,hc,sub_self]
  have hYM : Martingale Y ℱ μ := by
    apply martingale_of_condExp_sub_eq_zero_nat
    · intro k
      rw [show Y k = ∑ i ∈ range k,D i by funext ω; simp only [Y,Finset.sum_apply]]
      apply Finset.stronglyMeasurable_sum
      intro i hi
      have hi' : i+1 ≤ k := mem_range.mp hi
      have hi₀ : i ≤ k := (Nat.le_succ _).trans hi'
      exact ((capSmallIncrement_measurable hM r i).stronglyMeasurable.mono (ℱ.mono hi')).sub
        ((centeredDrift_stronglyMeasurable (M := M) (μ := μ) r i).mono (ℱ.mono hi₀))
    · intro k
      exact integrable_finsetSum _ (fun i _ => hD i)
    · intro i
      change μ[rowIncrement Y i | ℱ i] =ᵐ[μ] 0
      rw [hY]
      exact hCond i
  have hE : Integrable E μ := integrable_finsetSum _ (fun i _ => (hC i).abs)
  have hCMean (i : ℕ) : (∫ ω, |C i ω| ∂μ) ≤ ∫ ω,|R i ω| ∂μ := by
    let H := (smallJumpHistory M r i).indicator (fun _ => (1:ℝ))
    have hHm : StronglyMeasurable[ℱ i] H := stronglyMeasurable_const.indicator
      (smallJumpHistory_measurable hM r i)
    have hHb (ω : Ω) : |H ω| ≤ 1 := by by_cases hh : ω ∈ smallJumpHistory M r i <;> simp [H,hh]
    have hZero := predictable_increment_condExp_zero hM i H 1 hHm hHb
    have hInc : Integrable (rowIncrement M i) μ := (hM.integrable _).sub (hM.integrable _)
    have hHInt : Integrable (H*rowIncrement M i) μ := hInc.bdd_mul
      ((hHm.mono (ℱ.le i)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hHb ω)
    have hRem := removedLargeIncrement_integrable hM r i
    have hEq : W i = H*rowIncrement M i-R i := by
      apply eq_sub_iff_add_eq.mpr
      exact cap_add_removed M r i
    have hSub := condExp_sub hHInt hRem (ℱ i)
    have hAbs : ∀ᵐ ω ∂μ, |C i ω| = |μ[R i | ℱ i] ω| := by
      filter_upwards [centeredDrift_ae_eq (M := M) (ℱ := ℱ) (μ := μ) r hr i,hZero,hSub]
        with ω hc hz hs
      change C i ω = μ[W i | ℱ i] ω at hc
      rw [hc,hEq,hs]
      change |μ[(H*rowIncrement M i) | ℱ i] ω-μ[R i | ℱ i] ω| = _
      rw [hz,Pi.zero_apply,zero_sub,abs_neg]
    rw [integral_congr_ae hAbs]
    exact integral_abs_condExp_le _
  have hEMean : (∫ ω,E ω ∂μ) ≤ ∫ ω,J ω ∂μ := by
    unfold E
    rw [integral_finsetSum _ (fun i _ => (hC i).abs)]
    apply (sum_le_sum fun i _ => hCMean i).trans
    rw [← integral_finsetSum _ (fun i _ => (removedLargeIncrement_integrable hM r i).abs)]
    exact integral_mono (integrable_finsetSum _ (fun i _ => (removedLargeIncrement_integrable hM r i).abs))
      hJ (fun ω => removedLargeIncrement_sum_bound M r N ω (J ω) (hJ₀ ω) (fun i hi => hJbound i hi ω))
  refine ⟨Y,E,hYM,fun ω => by simp [Y],?_,fun ω => sum_nonneg (fun _ _ => abs_nonneg _),hE,hEMean,?_⟩
  · intro i ω
    rw [hY]
    exact (abs_sub _ _).trans (by
      rw [two_mul]
      exact add_le_add (capSmallIncrement_bound M r hr i ω) (centeredDrift_bound r hr i ω))
  · intro ω hgood k hk
    have hMs (i : ℕ) (hi : i < k) : |rowIncrement M i ω| ≤ r := (hJbound i (hi.trans_le hk) ω).trans hgood
    have hWgood (i : ℕ) (hi : i < k) : W i ω = rowIncrement M i ω := by
      have hHistory := (mem_smallJumpHistory M r i ω).mpr (fun j hj => hMs j (hj.trans hi))
      exact indicator_of_mem (show ω ∈ smallJumpHistory M r i ∩ {ω | |rowIncrement M i ω| ≤ r}
        from ⟨hHistory,hMs i hi⟩) _
    have hCsum : ∑ i ∈ range k, |C i ω| ≤ E ω :=
      sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => abs_nonneg _)
    constructor
    · have he : M k ω = ∑ i ∈ range k,rowIncrement M i ω := by
        have hh := sum_range_sub (fun i => M i ω) k
        rw [h₀,sub_zero] at hh
        exact hh.symm
      rw [he,show Y k ω = ∑ i ∈ range k,D i ω from rfl,← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum fun i hi => ?_).trans hCsum
      simp only [D,hWgood i (mem_range.mp hi),sub_sub_cancel_left,abs_neg,le_rfl]
    · unfold rowOptionalBracket
      simp only [hY]
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      have hStep (i : ℕ) (hi : i ∈ range k) :
          |(D i ω)^2-(rowIncrement M i ω)^2| ≤ (3*r)*|C i ω| := by
        have hMg := hMs i (mem_range.mp hi)
        have hC₀ := centeredDrift_bound (M := M) (ℱ := ℱ) (μ := μ) r hr i ω
        have hId : (D i ω)^2-(rowIncrement M i ω)^2 =
            (D i ω+rowIncrement M i ω)*(-C i ω) := by
          simp only [D,hWgood i (mem_range.mp hi)]
          ring
        have hB : |D i ω+rowIncrement M i ω| ≤ 3*r := (abs_add_le _ _).trans (by
          have hN : |D i ω| ≤ r+r := (abs_sub _ _).trans
            (add_le_add (capSmallIncrement_bound M r hr i ω) hC₀)
          linarith)
        rw [hId,abs_mul,abs_neg]
        exact mul_le_mul_of_nonneg_right hB (abs_nonneg _)
      exact (sum_le_sum hStep).trans (by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hCsum (by positivity))

end WP.Probability.SpineClassical
