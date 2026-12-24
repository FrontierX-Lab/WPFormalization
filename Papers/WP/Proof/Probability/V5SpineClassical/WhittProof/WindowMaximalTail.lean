import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.ExponentialMaximalTail

/-! Maximal deviations in a deterministic subinterval of a bounded row. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
  {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)

private def shiftedFiltration (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (s : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq i := ℱ (s+i)
  mono' := fun _ _ hij => ℱ.mono (Nat.add_le_add_left hij _)
  le' i := ℱ.le _

private def shiftedRow (M : ℕ → Ω → ℝ) (s k : ℕ) (ω : Ω) : ℝ := M (s+k) ω-M s ω

include hM in
private theorem martingale_shiftedRow (s : ℕ) :
    Martingale (shiftedRow M s) (shiftedFiltration ℱ s) μ := by
  refine ⟨?_,?_⟩
  · intro i
    exact (hM.stronglyMeasurable _).sub
      (hM.stronglyAdapted.stronglyMeasurable_le (Nat.le_add_right _ _))
  · intro i j hij
    have hs := (hM.stronglyAdapted.stronglyMeasurable_le (Nat.le_add_right s i))
    have hfix := condExp_of_stronglyMeasurable (ℱ.le (s+i)) hs (hM.integrable s)
    have hSub := condExp_sub (hM.integrable (s+j)) (hM.integrable s) (ℱ (s+i))
    have hNext := hM.condExp_ae_eq (Nat.add_le_add_left hij s)
    change μ[(M (s+j)-M s) | ℱ (s+i)] =ᵐ[μ] (M (s+i)-M s)
    filter_upwards [hSub,hNext] with ω hS hN
    rw [hS,Pi.sub_apply,Pi.sub_apply,hfix,hN]

private theorem shiftedRow_increment (M : ℕ → Ω → ℝ) (s k : ℕ) (ω : Ω) :
    rowIncrement (shiftedRow M s) k ω = rowIncrement M (s+k) ω := by
  simp only [rowIncrement,shiftedRow,Nat.add_assoc]
  ring

private theorem shiftedRow_optional_bracket (M : ℕ → Ω → ℝ) (s k : ℕ) (ω : Ω) :
    rowOptionalBracket (shiftedRow M s) k ω = rowOptionalBracket M (s+k) ω-rowOptionalBracket M s ω := by
  unfold rowOptionalBracket
  simp only [shiftedRow_increment]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.add_succ,sum_range_succ]
    ring

private lemma negRow_optional_bracket (M : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    rowOptionalBracket (-M) N ω = rowOptionalBracket M N ω := by
  unfold rowOptionalBracket
  apply sum_congr rfl
  intro k _
  have h : rowIncrement (-M) k ω = -rowIncrement M k ω := by
    simp only [rowIncrement,Pi.neg_apply]
    ring
  rw [h,neg_sq]

include hM in
theorem martingale_window_maximal_exponential_tail (s k : ℕ) (θ r a b : ℝ)
    (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hScale : θ*r ≤ 1/2)
    (hD : ∀ i < k, ∀ ω, |rowIncrement M (s+i) ω| ≤ r) :
    μ.real {ω | rowOptionalBracket M (s+k) ω-rowOptionalBracket M s ω ≤ b ∧
      ∃ i ≤ k, a ≤ |M (s+i) ω-M s ω|} ≤ 2*Real.exp (-(θ*a-2*θ^2*b)) := by
  let Y := shiftedRow M s
  have hY : Martingale Y (shiftedFiltration ℱ s) μ := martingale_shiftedRow hM s
  have hY₀ (ω : Ω) : Y 0 ω = 0 := by simp [Y,shiftedRow]
  have hYJ (i : ℕ) (hi : i < k) (ω : Ω) : |rowIncrement Y i ω| ≤ r := by
    rw [show rowIncrement Y i ω = rowIncrement M (s+i) ω from shiftedRow_increment M s i ω]
    exact hD i hi ω
  have hNegJ (i : ℕ) (hi : i < k) (ω : Ω) : |rowIncrement (-Y) i ω| ≤ r := by
    have h : rowIncrement (-Y) i ω = -rowIncrement Y i ω := by
      simp only [rowIncrement,Pi.neg_apply]
      ring
    rw [h,abs_neg]
    exact hYJ i hi ω
  let A : Set Ω := {ω | rowOptionalBracket Y k ω ≤ b ∧ ∃ i ≤ k, a ≤ Y i ω}
  let C : Set Ω := {ω | rowOptionalBracket (-Y) k ω ≤ b ∧ ∃ i ≤ k, a ≤ (-Y) i ω}
  let L := Real.exp (-(θ*a-2*θ^2*b))
  have hA : μ.real A ≤ L := by
    have h := bounded_increment_martingale_exponential_tail hY k hY₀ θ r a b hθ hr hScale hYJ
    dsimp only [L]
    rw [Real.exp_neg,← one_div]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [measureReal_def,mul_comm] using h)
  have hC : μ.real C ≤ L := by
    have h := bounded_increment_martingale_exponential_tail hY.neg k
      (fun ω => by simp only [Pi.neg_apply,hY₀,neg_zero]) θ r a b hθ hr hScale hNegJ
    dsimp only [L]
    rw [Real.exp_neg,← one_div]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [measureReal_def,mul_comm] using h)
  have hE : {ω | rowOptionalBracket M (s+k) ω-rowOptionalBracket M s ω ≤ b ∧
      ∃ i ≤ k, a ≤ |M (s+i) ω-M s ω|} ⊆ A ∪ C := by
    intro ω hω
    obtain ⟨hb,i,hi,hpos⟩ := hω
    have hQ : rowOptionalBracket Y k ω ≤ b := by
      simpa only [Y,shiftedRow_optional_bracket] using hb
    change a ≤ |Y i ω| at hpos
    rcases le_total 0 (Y i ω) with hg | hg
    · exact Or.inl ⟨hQ,i,hi,by rwa [abs_of_nonneg hg] at hpos⟩
    · exact Or.inr ⟨by simpa only [negRow_optional_bracket] using hQ,i,hi,by rwa [abs_of_nonpos hg] at hpos⟩
  exact (measureReal_mono hE (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add hA hC).trans_eq (by rw [two_mul])))

end WP.Probability.SpineClassical
