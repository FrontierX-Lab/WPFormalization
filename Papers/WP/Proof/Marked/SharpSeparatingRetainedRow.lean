import Papers.WP.Proof.Marked.SharpSeparatingLow

/-! Sum the exact retained separating errors over all finite topological
losses, preserving the sharp adjacent marking and degree powers. -/

noncomputable section
namespace WP.HigherOrder.V5
open Set Finset PowerSeries

set_option maxHeartbeats 1000000 in
-- Both stability guards and the genus-based finite source identity are used.
theorem actual_sharp_retained_separating_row (P : PsiTheory) :
    ∃ M₀ D B : ℝ, 2 ≤ M₀ ∧ 0 < D ∧ 1 ≤ B ∧
      ∀ M ≥ M₀, Real.exp (2/M) < mergerKernelRadius → ∃ C : ℝ, 0 < C ∧
        ∀ g t L : ℕ, L+1 < g → 2 ≤ L → ∀ d : List ℕ, ∀ Y ∈ Icc (0:ℝ) y₀,
          ∀ e E : ℕ → ℝ, (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ E i) →
          (∀ v : List ℕ, 1 ≤ v.length → ∀ i < L,
            |PowerSeries.coeff i (formalProfile P Y v)| ≤ e i*sharpProfileOrderWeight M i v^i) →
          (∀ g' : ℕ, ∀ v : List ℕ, 1 ≤ v.length → Stable g' v.length →
            ∀ i : ℕ, 1 ≤ i → i < L →
              |profile P g' v Y-truncationValue (formalProfile P Y v) i
                  (1/(complexity g' v.length:ℝ))| ≤
                E i*sharpProfileOrderWeight M i v^i/(complexity g' v.length:ℝ)^i) →
          let h := (complexity g (t::d).length:ℝ)
          |recursiveSeparatingWeightedLow P g t L d Y -
            truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L-1) t d) L (1/h)| ≤
            C*((t::d).length+M*L)^L*((t::d).sum+M*L)^(2*L-1)/h^L*
              (∑ r ∈ range L, if 2 ≤ r then D^r*separatingProfileErrorBudget B e E (L-r) else 0) := by
  obtain ⟨M₀,D,B,hM₀,hD,hB,hFixed⟩ := actual_sharp_retained_separating_fixed_loss P
  refine ⟨M₀,2*D,B,hM₀,by positivity,hB,?_⟩
  intro M hM hGap
  obtain ⟨C,hC,hStep⟩ := hFixed M hM hGap
  refine ⟨C,hC,?_⟩
  intro g t L hg hL d Y hY e E he hE hPC hPR
  let p := (t::d).length
  let h : ℝ := complexity g p
  let K := (p:ℝ)+M*L
  let X := ((t::d).sum:ℝ)+M*L
  let U := C*K^L*X^(2*L-1)/h^L
  let F (r : ℕ) := D^r*separatingProfileErrorBudget B e E (L-r)
  have hM2 : 2 ≤ M := hM₀.trans hM
  have hM0 : 0 ≤ M := by linarith
  have hX1 : 1 ≤ X := by
    have h := mul_le_mul_of_nonneg_right hM2 (Nat.cast_nonneg (α := ℝ) L)
    have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
    unfold X
    nlinarith only [h,hL',Nat.cast_nonneg (α := ℝ) (t::d).sum]
  have hh : 0 < h := by
    unfold h
    exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  have hU : 0 ≤ U := by unfold U K; positivity
  have hF (r : ℕ) : 0 ≤ F r := mul_nonneg (pow_nonneg hD.le _)
    (separatingProfileErrorBudget_nonneg B e E _ (zero_le_one.trans hB) he hE)
  change |recursiveSeparatingWeightedLow P g t L d Y-
      truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L-1) t d) L (1/h)| ≤ _
  have hEq := recursiveSeparatingWeightedLow_error_eq_card_of_genus P g t L d (by omega) Y hY hg
  change _-truncationValue _ _ (1/h)=_ at hEq
  rw [hEq]
  have hPoint : |separatingLowRemainder P g t L d Y| ≤
      U*(∑ j ∈ range L, ∑ s ∈ range (d.length+1),
        if 2 ≤ 2*j+s ∧ 2*j+s<L then F (2*j+s) else 0) := by
    unfold separatingLowRemainder
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    have hs'' : s ≤ d.length := Nat.le_of_lt_succ (mem_range.mp hs)
    by_cases hGuard : Stable j (s+1) ∧ 2 ≤ 2*j+s ∧ 2*j+s<L
    · rw [ite_eq_left hGuard,ite_eq_left hGuard.2]
      have hb := hStep g t L hg hL d Y hY e E he hE hPC hPR j s hs'' hGuard.1 hGuard.2.1 hGuard.2.2
      change _ ≤ C*D^(2*j+s)*K^L*X^(2*(L-(2*j+s)))/h^L*
        separatingProfileErrorBudget B e E (L-(2*j+s)) at hb
      apply hb.trans
      have hP : 2*(L-(2*j+s)) ≤ 2*L-1 := by omega
      have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 hP)
        (show 0 ≤ C*D^(2*j+s)*K^L/h^L*separatingProfileErrorBudget B e E (L-(2*j+s)) by
          exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hC.le (pow_nonneg hD.le _))
            (pow_nonneg (by unfold K; positivity) _)) (pow_nonneg hh.le _))
            (separatingProfileErrorBudget_nonneg B e E _ (zero_le_one.trans hB) he hE))
      convert he using 1 <;> (try dsimp only [U,F]) <;> ring
    · rw [ite_eq_right hGuard,abs_zero]
      exact mul_nonneg hU (by split_ifs; exact hF _; exact le_rfl)
  apply hPoint.trans
  have he := mul_le_mul_of_nonneg_left
    (finite_loss_rectangular_sum_bound 2 L (d.length+1) (by omega) F hF) hU
  refine he.trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro r _
  split_ifs
  · unfold F
    rw [mul_pow]
    ring
  · rfl

end WP.HigherOrder.V5
