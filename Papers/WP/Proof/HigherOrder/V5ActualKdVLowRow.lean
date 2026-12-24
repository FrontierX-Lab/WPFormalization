import Papers.WP.Proof.HigherOrder.V5ActualScalarRatioRow

/-! The true retained KdV scalar mass has minimum loss one. Actual
Gamma amplitudes and label counts consume exactly the topology loss. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_kdv_low_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ B M₀ : ℝ, 2 ≤ B ∧ 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ L : ℕ, 2 ≤ L → ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4, ExponentialRemainderStage P M A σ₁ st q (E q)) →
      ∀ g p : ℕ, 2 ≤ p → Stable g p → 1 ≤ complexity g p →
      exponentialOrderScale M a p L / (complexity g p : ℝ) < 1 / 2 → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |kdvActualLowMass P g p L Y - truncationValue (kdvFormalLowSeries P Y p L) L (1 / (complexity g p : ℝ))| ≤
        exponentialOrderScale M a p L ^ L / (complexity g p : ℝ) ^ L *
          ((∑ k ∈ Finset.range L, if 1 ≤ k then B ^ k * E (L - k) else 0) + B ^ L) := by
  obtain ⟨C, B, Mc, hC, hB, hMc, hprof, hscalar⟩ := selected_actual_coefficients_ge_one P σ₀ hσ₀ (by linarith)
  obtain ⟨K, hK, hratio⟩ := actual_scalar_ratio_single_weight P C B Mc σ₀ hC hB hMc hσ₀ hprof hscalar
  obtain ⟨T, hT, hsmallW⟩ := smallW_real_uniform_complexity_bound P
  let D := T * K
  let B' := 2 * max (2 * D) (8 * B)
  let M₀ := max 2 (max (2 * A) (Mc * A))
  have hD : 0 < D := by dsimp [D]; positivity
  have hB' : 2 ≤ B' := by dsimp [B']; linarith [le_max_right (2 * D) (8 * B)]
  refine ⟨B', M₀, hB', le_max_left _ _, ?_⟩
  intro M hM a ha haA L hL E hE hprev g p hp _hs hh hsmall Y hY
  have hAM : 2 * A ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMcM : Mc * A ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM0 : 0 ≤ M := by linarith
  have haM : a ≤ M := by linarith
  let Z := exponentialOrderScale M a p L
  let h : ℝ := complexity g p
  let Q : ℕ → ℝ := fun r => (∑ i ∈ Finset.range (L - r), (8 * B) ^ i * E (L - r - i)) + (8 * B) ^ (L - r)
  let F : ℕ → ℝ := fun r => D ^ r * Q r
  have hQ : ∀ r, 0 ≤ Q r := by
    intro r
    exact add_nonneg (Finset.sum_nonneg (fun i hi => mul_nonneg (by positivity) (hE _))) (by positivity)
  have hF : ∀ r, 0 ≤ F r := fun r => mul_nonneg (pow_nonneg hD.le _) (hQ r)
  have hh0 : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g p by omega)
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0 ha _ _
  have hZL : (L : ℝ) ≤ Z := order_le_exponentialOrderScale ha haM
  have hZp : (p : ℝ) + 2 * L ≤ Z := by
    have hb : 2 * (L : ℝ) ≤ M * L / a := (le_div_iff₀ ha).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right (show 2 * a ≤ M by linarith) (Nat.cast_nonneg (α := ℝ) L)])
    dsimp [Z, exponentialOrderScale]
    linarith
  have hκ : (L : ℝ) / h ≤ 1 := ((div_le_div_of_nonneg_right hZL hh0.le).trans hsmall.le).trans (by norm_num)
  have hg := linear_weight_parent_genus_large g p L M A a hAM ha haA hh hsmall
  have hatom (j s : ℕ) (hsMem : s < p - 1) (hjs : Stable j (s + 2)) (hr : 1 ≤ 2 * j + s) (hrL : 2 * j + s < L) :
      |(Nat.choose (p - 2) s : ℝ) * W P j (s + 2) Y| *
        |W P (g - j) (p - s) Y / W P g p Y - truncationValue (ratioSeries Y (formalHierarchyJet P Y) p j s) L (1 / h)| ≤
        Z ^ L / h ^ L * F (2 * j + s) := by
    let r := 2 * j + s
    have hrR : (r : ℝ) ≤ L := by exact_mod_cast hrL.le
    obtain ⟨hjg, hlarge⟩ := low_loss_split_child_valid_of_genus g p j s L hg hrL.le (by omega)
    have hlin : 2 * (r : ℝ) ≤ h := by
      have ht := (div_lt_iff₀ hh0).mp hsmall
      change Z < 1 / 2 * h at ht
      linarith
    have hb := hratio M A σ₁ a hA hAM hMcM hσσ ha haA g p j s L hjg (by omega) hlarge hr hrL Y hY hlin hκ E hE hprev
    have hw := hsmallW j (List.replicate (s + 2) 0) (by simpa only [List.length_replicate] using hjs) (by simp) Y hY
    have hc : complexity j (List.replicate (s + 2) 0).length = r := by simp only [List.length_replicate]; unfold complexity; dsimp [r]; omega
    rw [hc] at hw
    change |W P j (s + 2) Y| ≤ _ at hw
    have hΓ := kdv_label_gamma_budget p r s hr (by dsimp [r]; omega)
    have hscale : (p : ℝ) + r ≤ Z := by linarith
    have hw' : |(Nat.choose (p - 2) s : ℝ) * W P j (s + 2) Y| ≤ T ^ r * Z ^ r := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (Nat.choose (p - 2) s : ℝ) * (Real.Gamma (r : ℝ) * T ^ r) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
        _ ≤ ((p : ℝ) + r) ^ r * T ^ r := by convert mul_le_mul_of_nonneg_right hΓ (by positivity : 0 ≤ T ^ r) using 1; ring
        _ ≤ _ := by convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale r) (by positivity : 0 ≤ T ^ r) using 1; ring
    have ht := mul_le_mul hw' hb (abs_nonneg _) (by positivity : 0 ≤ T ^ r * Z ^ r)
    apply ht.trans_eq
    have hpow : Z ^ r * Z ^ (L - r) = Z ^ L := by rw [← pow_add, Nat.add_sub_of_le hrL.le]
    calc
      _ = (T * K) ^ r * (Z ^ r * Z ^ (L - r)) / h ^ L * Q r := by rw [mul_pow]; ring
      _ = _ := by rw [hpow]; dsimp [F, D]; ring
  rw [kdv_low_remainder_pairing]
  have hb : |∑ j ∈ Finset.range L, ∑ s ∈ Finset.range (p - 1),
      if Stable j (s + 2) ∧ 1 ≤ 2 * j + s ∧ 2 * j + s < L then
        (Nat.choose (p - 2) s : ℝ) * W P j (s + 2) Y *
          (W P (g - j) (p - s) Y / W P g p Y - truncationValue (ratioSeries Y (formalHierarchyJet P Y) p j s) L (1 / h)) else 0| ≤
      Z ^ L / h ^ L * (∑ j ∈ Finset.range L, ∑ s ∈ Finset.range (p - 1),
        if 1 ≤ 2 * j + s ∧ 2 * j + s < L then F (2 * j + s) else 0) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    by_cases hc : Stable j (s + 2) ∧ 1 ≤ 2 * j + s ∧ 2 * j + s < L
    · rw [ite_eq_left hc, ite_eq_left hc.2, abs_mul]
      exact hatom j s (Finset.mem_range.mp hs) hc.1 hc.2.1 hc.2.2
    · rw [ite_eq_right hc, abs_zero]
      apply mul_nonneg (by positivity)
      split_ifs
      · exact hF _
      · exact le_rfl
  apply hb.trans
  have hrect := finite_loss_rectangular_sum_bound 1 L (p - 1) (by omega) F hF
  have ht := mul_le_mul_of_nonneg_left hrect (show 0 ≤ Z ^ L / h ^ L by positivity)
  have ht' : Z ^ L / h ^ L * (∑ j ∈ Finset.range L, ∑ s ∈ Finset.range (p - 1),
      if 1 ≤ 2 * j + s ∧ 2 * j + s < L then F (2 * j + s) else 0) ≤
      Z ^ L / h ^ L * (∑ r ∈ Finset.range L, if 1 ≤ r then (2 * D) ^ r * Q r else 0) := by
    convert ht using 1
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs
    · dsimp [F]; rw [mul_pow]; ring
    · rfl
  exact ht'.trans (mul_le_mul_of_nonneg_left
    (finite_strict_loss_geometric_convolution (2 * D) (8 * B) (by positivity) (by positivity) 1 L E hE) (by positivity))

#print axioms actual_kdv_low_exponential_row
end WP.HigherOrder.V5
