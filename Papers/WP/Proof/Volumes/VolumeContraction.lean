import Papers.WP.Proof.Statements.Volumes

noncomputable section
namespace WP

lemma mixedBracket_eq_scaled_normalized_zero_contraction (P : PsiTheory)
    (g : ℕ) (d : List ℕ) :
    mixedBracket P g d = (4 : ℝ)^(dimension g d.length) * normalized P g d 0 := by
  have hr0 : r 0 = Real.pi^2/2 := by
    have he := (stationary_root_proof 0 ⟨le_rfl, y₀_pos⟩).2.2.2
    rw [Delta, T_zero_value, sub_zero] at he
    linarith
  by_cases hd : d.sum ≤ dimension g d.length
  · simp only [mixedBracket, normalized, ne_of_lt y₀_pos, ite_false, a_zero,
      one_pow, one_mul, hr0]
    have he : (2*Real.pi^2 : ℝ)^(deficit g d) =
        (4 : ℝ)^(deficit g d)*(Real.pi^2/2 : ℝ)^(deficit g d) := by
      rw [← mul_pow]
      congr 1
      ring
    rw [he]
    have hn : dimension g d.length = d.sum + deficit g d := by
      unfold deficit
      omega
    rw [hn, pow_add]
    ring
  · have hz : shifted P g d 0 = 0 := by simp [shifted, hd]
    simp [mixedBracket, normalized, ne_of_lt y₀_pos, hz]

lemma volumeModel_eq_scaled_normalized_zero_contraction (P : PsiTheory) (g n : ℕ) :
    volumeModel P g n = (4 : ℝ)^(dimension g n) *
      normalized P g (List.replicate n 0) 0 := by
  simpa only [volumeModel, List.length_replicate] using
    mixedBracket_eq_scaled_normalized_zero_contraction P g (List.replicate n 0)

/-- Trading two cusp markings for one genus preserves complexity and can only
increase the numerical cusp volume. -/
theorem volume_cusp_contraction_proved (P : PsiTheory) (g p : ℕ)
    (hg : 1 ≤ g) (hp : 2 ≤ p) :
    volumeModel P (g-1) (p+2) ≤ volumeModel P g p := by
  have hY : (0 : ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hsum : 0 ≤ ∑ j ∈ Finset.range (g+1), ∑ s ∈ Finset.range (p-1),
      (Nat.choose (p-2) s : ℝ) * normalized P j (List.replicate (s+2) 0) 0 *
        normalized P (g-j) (List.replicate (p-s) 0) 0 := by
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro s hs
    have hs' : s < p-1 := Finset.mem_range.mp hs
    apply mul_nonneg
    · apply mul_nonneg (Nat.cast_nonneg _)
      exact normalized_nonneg_nonempty P j (List.replicate (s+2) 0)
        (by simp) 0 hY
    · exact normalized_nonneg_nonempty P (g-j) (List.replicate (p-s) 0)
        (by simp only [List.length_replicate]; omega) 0 hY
  have hk := shifted_kdv P g p hg hp 0 hY
  have hlen : (1 :: List.replicate (p-1) 0).length = p := by
    simp only [List.length_cons, List.length_replicate]
    omega
  have hm := normalized_le_all_zero P g (1 :: List.replicate (p-1) 0)
    (by rw [hlen]; unfold Stable; omega) 0 hY
  rw [hlen] at hm
  have hnormalized : normalized P (g-1) (List.replicate (p+2) 0) 0 ≤
      4 * normalized P g (List.replicate p 0) 0 := by linarith
  have hdim : dimension g p = dimension (g-1) (p+2) + 1 := by
    unfold dimension
    omega
  rw [volumeModel_eq_scaled_normalized_zero_contraction,
    volumeModel_eq_scaled_normalized_zero_contraction, hdim, pow_succ]
  calc
    _ ≤ (4 : ℝ)^(dimension (g-1) (p+2)) *
        (4 * normalized P g (List.replicate p 0) 0) :=
      mul_le_mul_of_nonneg_left hnormalized (by positivity)
    _ = _ := by ring

/-- Exact finite reduction to at most three cusp markings. -/
theorem exists_volume_contraction_small_cusps (P : PsiTheory) (a b : ℕ)
    (hs : Stable a b) :
    ∃ a' b' : ℕ, b' ≤ 3 ∧ Stable a' b' ∧
      complexity a' b' = complexity a b ∧
      volumeModel P a b ≤ volumeModel P a' b' := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b ≤ 3
    · exact ⟨a, b, hb, hs, rfl, le_rfl⟩
    have hs' : Stable (a+1) (b-2) := by unfold Stable at hs ⊢; omega
    obtain ⟨a', b', hb', hstable, hc, hv⟩ := ih (b-2) (by omega) (a+1) hs'
    have hstep : volumeModel P a b ≤ volumeModel P (a+1) (b-2) := by
      have ht := volume_cusp_contraction_proved P (a+1) (b-2) (by omega) (by omega)
      simpa only [Nat.add_sub_cancel, show b-2+2=b by omega] using ht
    have hcomp : complexity (a+1) (b-2) = complexity a b := by
      unfold complexity
      omega
    exact ⟨a', b', hb', hstable, hc.trans hcomp, hstep.trans hv⟩

/-- Complexity at least two ensures that the final small-cusp type has
positive genus, as needed for fixed-cusp large-genus upper bounds. -/
theorem exists_volume_contraction_positive_genus (P : PsiTheory) (a b : ℕ)
    (hs : Stable a b) (hc : 2 ≤ complexity a b) :
    ∃ a' b' : ℕ, 1 ≤ a' ∧ b' ≤ 3 ∧ Stable a' b' ∧
      complexity a' b' = complexity a b ∧
      volumeModel P a b ≤ volumeModel P a' b' := by
  obtain ⟨a', b', hb', hstable, he, hv⟩ :=
    exists_volume_contraction_small_cusps P a b hs
  have ha' : 1 ≤ a' := by
    unfold complexity at hc he
    omega
  exact ⟨a', b', ha', hb', hstable, he, hv⟩

end WP
