import Papers.WP.Proof.External.IntersectionTheory
import Papers.WP.Proof.HigherOrder.ShiftedDilaton
import Papers.WP.Proof.Intersection.CriticalComparison
import Papers.WP.Proof.Intersection.ProfileMonotone
import Papers.WP.Proof.Marked.UnmarkedReduction
import Mathlib.Analysis.Real.Pi.Bounds

/-! Positivity follows from the numerical shifted dilaton equation at the
physical parameter zero. Its alternating coefficients have strictly
decreasing magnitude, and the one-mark amplitudes are decreasing in degree. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.ShortTight.ClassicalClosedKappa

private theorem alternating_split (a : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 2), (-1 : ℝ)^j * a j) =
      a 0 - a 1 + ∑ j ∈ Finset.range N, (-1 : ℝ)^j * a (j + 2) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hs : (∑ j ∈ Finset.range N, (-1 : ℝ)^(j + 1 + 1) * a (j + 1 + 1)) =
      ∑ j ∈ Finset.range N, (-1 : ℝ)^j * a (j + 2) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show j + 1 + 1 = j + 2 by omega, pow_add]
    norm_num
  rw [hs]
  norm_num only [pow_zero, one_mul, pow_one, neg_mul]
  ring

private theorem alternating_nonneg (N : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hdec : ∀ j, a (j + 1) ≤ a j) :
    0 ≤ ∑ j ∈ Finset.range N, (-1 : ℝ)^j * a j := by
  induction N using Nat.twoStepInduction generalizing a with
  | zero => simp
  | one => simpa using ha 0
  | more N hm _ =>
    have ht := hm (fun j => a (j + 2)) (fun j => ha (j + 2))
      (fun j => by simpa only [Nat.add_right_comm] using hdec (j + 2))
    rw [alternating_split]
    exact add_nonneg (sub_nonneg.mpr (hdec 0)) ht

private def dilatonMagnitude (j : ℕ) : ℝ :=
  (Real.pi ^ 2 / 2)^j / ((j.factorial : ℝ) * (oddFactorial (j + 1) : ℝ))

private theorem dilatonMagnitude_pos (j : ℕ) : 0 < dilatonMagnitude j := by
  unfold dilatonMagnitude
  have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have ho : 0 < (oddFactorial (j + 1) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (oddFactorial_ne_zero (j + 1))
  positivity

private theorem dilatonMagnitude_succ_lt (j : ℕ) :
    dilatonMagnitude (j + 1) < dilatonMagnitude j := by
  have hpi : Real.pi ^ 2 / 2 < (5 : ℝ) := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos,
      mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0 < Real.pi + 3.15 by positivity)]
  have hd : (5 : ℝ) ≤ ((j : ℝ) + 1) * (2 * ((j : ℝ) + 1) + 3) := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    nlinarith [hj, sq_nonneg (j : ℝ)]
  have he : dilatonMagnitude (j + 1) =
      dilatonMagnitude j *
        ((Real.pi ^ 2 / 2) / (((j : ℝ) + 1) * (2 * ((j : ℝ) + 1) + 3))) := by
    have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have ho : (oddFactorial (j + 1) : ℝ) ≠ 0 := by
      exact_mod_cast oddFactorial_ne_zero (j + 1)
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    have ht : 2 * ((j : ℝ) + 1) + 3 ≠ 0 := by positivity
    unfold dilatonMagnitude
    rw [pow_succ (Real.pi ^ 2 / 2) j, Nat.factorial_succ j, oddFactorial_succ (j + 1)]
    push_cast
    field_simp [hf, ho, hj, ht]
  rw [he]
  exact mul_lt_of_lt_one_right (dilatonMagnitude_pos j)
    ((div_lt_one (lt_of_lt_of_le (by norm_num) hd)).mpr (hpi.trans_le hd))

/-- The original finite descendant sum in every stable closed genus. -/
theorem closed_kappa_descendant_sum_pos (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    0 < WP.External.kappaPsiSum P g [] := by
  let a : ℕ → ℝ := fun j => dilatonMagnitude j * normalized P g [j + 1] 0
  have hY : (0 : ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hst : Stable g 0 := by unfold Stable; omega
  have hst1 : Stable g 1 := by unfold Stable; omega
  have hd1 : ([1] : List ℕ).sum ≤ dimension g ([1] : List ℕ).length := by
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]
    unfold dimension
    omega
  have hU1 : 0 < normalized P g [1] 0 := by
    have hcomplexity : 1 ≤ complexity g ([1] : List ℕ).length := by
      simp only [List.length_cons, List.length_nil, Nat.zero_add, complexity]
      omega
    have hM : 0 < model g [1] y₀ := by
      rw [model_critical g [1] hcomplexity]
      have hdegree : 0 < complexity g ([1] : List ℕ).length + deficit g [1] := by omega
      have hGamma := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hdegree)
      positivity
    have hr : 0 < ratio P g [1] y₀ :=
      lt_of_lt_of_le (by positivity) (critical_ratio_zero_bounds P g [1]
        (by simpa using hst1) hd1).1
    have hp : 0 < normalized P g [1] y₀ := (div_pos_iff_of_pos_right hM).mp hr
    exact hp.trans_le (normalized_pi_le P g [1] (by simp) 0 hY)
  have hU (j : ℕ) : 0 ≤ normalized P g [j + 1] 0 :=
    normalized_nonneg_nonempty P g _ (by simp) 0 hY
  have hdec (j : ℕ) : normalized P g [j + 1 + 1] 0 ≤ normalized P g [j + 1] 0 :=
    normalized_cons_raise_le P g (j + 1) [] (by simpa using hst1) 0 hY
  have ha (j : ℕ) : 0 ≤ a j := mul_nonneg (dilatonMagnitude_pos j).le (hU j)
  have hadec (j : ℕ) : a (j + 1) ≤ a j := by
    exact (mul_le_mul_of_nonneg_left (hdec j) (dilatonMagnitude_pos (j + 1)).le).trans
      (mul_le_mul_of_nonneg_right (dilatonMagnitude_succ_lt j).le (hU j))
  have hstrict : a 1 < a 0 := by
    exact (mul_le_mul_of_nonneg_left (hdec 0) (dilatonMagnitude_pos 1).le).trans_lt
      (mul_lt_mul_of_pos_right (dilatonMagnitude_succ_lt 0) hU1)
  have hdim : dimension g 1 = dimension g 0 + 1 := by unfold dimension; omega
  obtain ⟨N, hN⟩ : ∃ N, dimension g 1 = N + 2 :=
    ⟨dimension g 1 - 2, by unfold dimension; omega⟩
  have hsum : 0 < ∑ j ∈ Finset.range (dimension g 1), (-1 : ℝ)^j * a j := by
    rw [hN, alternating_split]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hstrict)
      (alternating_nonneg N (fun j => a (j + 2)) (fun j => ha (j + 2))
        (fun j => by simpa only [Nat.add_right_comm] using hadec (j + 2)))
  have hD := shifted_dilaton_proof P g 0 hst 0 ⟨le_rfl, y₀_pos⟩
  simp only [Nat.zero_add, List.replicate_zero, Complex.ofReal_zero, a_zero, one_mul, r_zero_parameter] at hD
  rw [Finset.sum_range_succ'] at hD
  simp only [show ¬ (1 : ℕ) ≤ 0 by decide, ite_false, add_zero] at hD
  have hsigned : (complexity g 0 : ℝ) * normalized P g [] 0 =
      ∑ j ∈ Finset.range (dimension g 1), (-1 : ℝ)^j * a j := by
    rw [hD]
    apply Finset.sum_congr rfl
    intro j _
    have hj : 1 ≤ j + 1 := by omega
    rw [if_pos hj, iteratedDeriv_X_zero_re (j + 1) hj]
    simp only [Nat.add_sub_cancel]
    unfold a dilatonMagnitude
    have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have ho : (oddFactorial (j + 1) : ℝ) ≠ 0 := by
      exact_mod_cast oddFactorial_ne_zero (j + 1)
    field_simp [hf, ho] <;> ring
  have hnorm : 0 < normalized P g [] 0 :=
    pos_of_mul_pos_right (hsigned.symm ▸ hsum) (Nat.cast_nonneg _)
  have hk := mixed_transform P g [] (by simpa using hst) (by simp)
  simp only [List.sum_nil, pow_zero, one_mul, List.map_nil, List.prod_nil] at hk
  change mixedBracket P g [] / (2 * Real.pi ^ 2)^(deficit g []) =
    External.kappaPsiSum P g [] at hk
  rw [← hk]
  have hn : normalized P g [] 0 =
      (Real.pi ^ 2 / 2)^(deficit g []) * shifted P g [] 0 := by
    simp [normalized, ne_of_lt y₀_pos, a_zero, r_zero_parameter]
  have hshift : 0 < shifted P g [] 0 := by
    rw [hn] at hnorm
    exact pos_of_mul_pos_right hnorm (by positivity)
  unfold mixedBracket
  simp only [List.sum_nil, pow_zero, one_mul]
  exact div_pos (mul_pos (by positivity) hshift) (by positivity)

end WP.V5.Stage1.ShortTight.ClassicalClosedKappa
