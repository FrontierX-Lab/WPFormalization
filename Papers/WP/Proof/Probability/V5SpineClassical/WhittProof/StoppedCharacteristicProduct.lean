import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.OptionalBracketTail
import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.CharacteristicProductBounds

/-! The unit expected complex product at the optional square-sum stopping index. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Filter Set Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
  {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)

/-- Keep the increment precisely when the previous observed square sum has not crossed the cap. -/
def squareCappedIncrement (M : ℕ → Ω → ℝ) (b : ℝ) (i : ℕ) : Ω → ℝ :=
  {ω | rowOptionalBracket M i ω ≤ b}.indicator (rowIncrement M i)

lemma rowOptionalBracket_monotone (M : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun k => rowOptionalBracket M k ω) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun i _ _ => sq_nonneg (rowIncrement M i ω))

lemma squareCappedIncrement_eq_of_terminal_le (M : ℕ → Ω → ℝ) (N : ℕ)
    (b : ℝ) (ω : Ω) (h : rowOptionalBracket M N ω ≤ b) (i : ℕ) (hi : i ≤ N) :
    squareCappedIncrement M b i ω = rowIncrement M i ω :=
  indicator_of_mem (show ω ∈ {x | rowOptionalBracket M i x ≤ b} from
    (rowOptionalBracket_monotone M ω hi).trans h) _

lemma squareCappedIncrement_optional_bracket_le (M : ℕ → Ω → ℝ) (N : ℕ) (b r : ℝ)
    (hb : 0 ≤ b) (_hr : 0 ≤ r) (ω : Ω) (hD : ∀ i < N, |rowIncrement M i ω| ≤ r) :
    ∑ i ∈ range N,(squareCappedIncrement M b i ω)^2 ≤ b+r^2 := by
  classical
  let τ := stoppedEnergyFirstIndex N (fun k => b < rowOptionalBracket M k ω)
  have hτ : τ ≤ N := stoppedEnergyFirstIndex_le _ _
  have he (i : ℕ) (hi : i ∈ range N) : squareCappedIncrement M b i ω =
      if i < τ then rowIncrement M i ω else 0 := by
    have h : i < τ ↔ rowOptionalBracket M i ω ≤ b := by
      rw [show (i < τ) ↔ i < N ∧ ∀ j ≤ i, ¬ b < rowOptionalBracket M j ω from
        stoppedEnergyFirstIndex_gt _ _ _]
      exact ⟨fun h => le_of_not_gt (h.2 i le_rfl),fun h => ⟨mem_range.mp hi,fun j hj =>
        not_lt_of_ge ((rowOptionalBracket_monotone M ω hj).trans h)⟩⟩
    by_cases hτ' : i < τ
    · have hmem : ω ∈ {ω | rowOptionalBracket M i ω ≤ b} := h.mp hτ'
      simp only [squareCappedIncrement,indicator_of_mem hmem,ite_eq_left hτ']
    · have hmem : ω ∉ {ω | rowOptionalBracket M i ω ≤ b} := fun hn => hτ' (h.mpr hn)
      simp only [squareCappedIncrement,indicator_of_notMem hmem,ite_eq_right hτ']
  have hsum : (∑ i ∈ range N,(squareCappedIncrement M b i ω)^2) = rowOptionalBracket M τ ω := by
    have hsq (i : ℕ) (hi : i ∈ range N) : (squareCappedIncrement M b i ω)^2 =
        if i < τ then (rowIncrement M i ω)^2 else 0 := by rw [he i hi]; split_ifs <;> simp
    rw [sum_congr rfl hsq,sum_range_prefix_indicator _ N τ hτ]
    exact rfl
  rw [hsum]
  cases hτeq : τ with
  | zero => simp only [rowOptionalBracket,range_zero,sum_empty]; positivity
  | succ k =>
    have hLt : k < stoppedEnergyFirstIndex N (fun k => b < rowOptionalBracket M k ω) := by
      change k < τ
      omega
    have hPrev : rowOptionalBracket M k ω ≤ b := le_of_not_gt
      ((stoppedEnergyFirstIndex_gt _ _ _).mp hLt |>.2 k le_rfl)
    unfold rowOptionalBracket
    rw [sum_range_succ]
    exact add_le_add hPrev (sq_abs (rowIncrement M k ω) ▸
      pow_le_pow_left₀ (abs_nonneg _) (hD k (by omega)) 2)

include hM in
private lemma squareCappedIncrement_measurable (b : ℝ) (i : ℕ) :
    Measurable[ℱ (i+1)] (squareCappedIncrement M b i) := by
  have hV := (rowOptionalBracket_measurable hM i i le_rfl).mono (ℱ.mono (Nat.le_succ i)) le_rfl
  have hD := (hM.stronglyMeasurable (i+1)).measurable.sub
    (hM.stronglyAdapted.stronglyMeasurable_le (Nat.le_succ i)).measurable
  letI : MeasurableSpace Ω := ℱ (i+1)
  exact hD.indicator (measurableSet_le hV measurable_const)

include hM in
/-- The stopped complex product has expectation one. Its compensation uses
only the given discrete martingale and the predictable square-sum cut. -/
theorem integral_square_capped_characteristic_product (N : ℕ) (b r : ℝ) (hr : 0 ≤ r)
    (hD : ∀ i < N, ∀ ω, |rowIncrement M i ω| ≤ r) :
    (∫ ω, ∏ i ∈ range N,(1+Complex.I*(squareCappedIncrement M b i ω:ℂ)) ∂μ) = 1 := by
  classical
  let d := squareCappedIncrement M b
  let P (i : ℕ) (ω : Ω) : ℂ := ∏ j ∈ range i,(1+Complex.I*(d j ω:ℂ))
  have hCap (i : ℕ) (hi : i < N) (ω : Ω) : |d i ω| ≤ r := by
    by_cases h : ω ∈ {ω | rowOptionalBracket M i ω ≤ b}
    · simpa only [d,squareCappedIncrement,indicator_of_mem h] using hD i hi ω
    · simp only [d,squareCappedIncrement,indicator_of_notMem h,abs_zero]
      exact hr
  have hPmeas (i : ℕ) : Measurable[ℱ i] (P i) := by
    unfold P
    apply Finset.measurable_prod
    intro j hj
    have h := (squareCappedIncrement_measurable hM b j).mono (ℱ.mono (mem_range.mp hj)) le_rfl
    exact measurable_const.add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h))
  have hPbound (i : ℕ) (hi : i ≤ N) (ω : Ω) : ‖P i ω‖ ≤ Real.exp ((i:ℝ)*r^2/2) := by
    apply (norm_characteristic_product_le i (fun j => d j ω)).trans
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ ∑ j ∈ range i,r^2 := sum_le_sum fun j hj => by
        rw [← sq_abs (d j ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCap j ((mem_range.mp hj).trans_le hi) ω) _
      _ = _ := by simp [nsmul_eq_mul]
  have hInt (i : ℕ) (hi : i ≤ N) : Integrable (P i) μ :=
    Integrable.of_bound (((hPmeas i).mono (ℱ.le i) le_rfl).aestronglyMeasurable) _
      (Eventually.of_forall (hPbound i hi))
  have hStep (i : ℕ) (hi : i < N) : (∫ ω, P (i+1) ω ∂μ) = ∫ ω,P i ω ∂μ := by
    let H := {ω | rowOptionalBracket M i ω ≤ b}
    have hH : MeasurableSet[ℱ i] H := measurableSet_le
      (rowOptionalBracket_measurable hM i i le_rfl) measurable_const
    let Wre := H.indicator (fun ω => (P i ω*Complex.I).re)
    let Wim := H.indicator (fun ω => (P i ω*Complex.I).im)
    have hPImag : Measurable[ℱ i] (fun ω => P i ω*Complex.I) := (hPmeas i).mul_const _
    have hRe : StronglyMeasurable[ℱ i] Wre := (Complex.continuous_re.measurable.comp hPImag |>.indicator hH).stronglyMeasurable
    have hIm : StronglyMeasurable[ℱ i] Wim := (Complex.continuous_im.measurable.comp hPImag |>.indicator hH).stronglyMeasurable
    have hB (ω : Ω) : ‖P i ω*Complex.I‖ ≤ Real.exp ((i:ℝ)*r^2/2) := by
      simpa only [norm_mul,Complex.norm_I,mul_one] using hPbound i hi.le ω
    have hBre (ω : Ω) : |Wre ω| ≤ Real.exp ((i:ℝ)*r^2/2) := by
      by_cases h : ω ∈ H
      · rw [show Wre ω = (P i ω*Complex.I).re from indicator_of_mem h _]
        exact (Complex.abs_re_le_norm _).trans (hB ω)
      · rw [show Wre ω = 0 from indicator_of_notMem h _,abs_zero]
        exact (Real.exp_pos _).le
    have hBim (ω : Ω) : |Wim ω| ≤ Real.exp ((i:ℝ)*r^2/2) := by
      by_cases h : ω ∈ H
      · rw [show Wim ω = (P i ω*Complex.I).im from indicator_of_mem h _]
        exact (Complex.abs_im_le_norm _).trans (hB ω)
      · rw [show Wim ω = 0 from indicator_of_notMem h _,abs_zero]
        exact (Real.exp_pos _).le
    have hDiff (ω : Ω) : P (i+1) ω-P i ω = P i ω*Complex.I*(d i ω:ℂ) := by
      unfold P
      rw [prod_range_succ]
      ring
    have hIntDiff := (hInt (i+1) (by omega)).sub (hInt i hi.le)
    have hZero : (∫ ω, P (i+1) ω-P i ω ∂μ) = 0 := by
      apply Complex.ext
      · change RCLike.re (∫ ω, (P (i+1)-P i) ω ∂μ) = 0
        rw [← integral_re hIntDiff]
        change (∫ ω, (P (i+1) ω-P i ω).re ∂μ) = 0
        have he (ω : Ω) : (P (i+1) ω-P i ω).re = Wre ω*rowIncrement M i ω := by
          rw [hDiff]
          by_cases h : ω ∈ H
          · have hd : d i ω = rowIncrement M i ω := indicator_of_mem h _
            simp only [hd,Wre,indicator_of_mem h,Complex.mul_re,Complex.ofReal_im,mul_zero,
              sub_zero,Complex.ofReal_re]
          · have hd : d i ω = 0 := indicator_of_notMem h _
            simp only [hd,Wre,indicator_of_notMem h,Complex.ofReal_zero,mul_zero,zero_mul,Complex.zero_re]
        simp_rw [he]
        exact (predictable_increment_mean_zero hM i Wre _ hRe hBre).2
      · change RCLike.im (∫ ω, (P (i+1)-P i) ω ∂μ) = 0
        rw [← integral_im hIntDiff]
        change (∫ ω, (P (i+1) ω-P i ω).im ∂μ) = 0
        have he (ω : Ω) : (P (i+1) ω-P i ω).im = Wim ω*rowIncrement M i ω := by
          rw [hDiff]
          by_cases h : ω ∈ H
          · have hd : d i ω = rowIncrement M i ω := indicator_of_mem h _
            simp only [hd,Wim,indicator_of_mem h,Complex.mul_im,Complex.ofReal_im,mul_zero,
              zero_add,Complex.ofReal_re]
          · have hd : d i ω = 0 := indicator_of_notMem h _
            simp only [hd,Wim,indicator_of_notMem h,Complex.ofReal_zero,mul_zero,zero_mul,Complex.zero_im]
        simp_rw [he]
        exact (predictable_increment_mean_zero hM i Wim _ hIm hBim).2
    rw [integral_sub (hInt (i+1) (by omega)) (hInt i hi.le),sub_eq_zero] at hZero
    exact hZero
  have hAll (i : ℕ) (hi : i ≤ N) : (∫ ω, P i ω ∂μ) = 1 := by
    induction i with
    | zero => simp [P]
    | succ i ih => exact (hStep i (by omega)).trans (ih (by omega))
  exact hAll N le_rfl

end WP.Probability.SpineClassical
