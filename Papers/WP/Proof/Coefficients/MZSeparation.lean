import Papers.WP.Proof.Coefficients.MZGenus

/-! Termwise control of the separating convolution by two-marked volumes.
The induction only uses the two-marked growth bound in strictly lower genera. -/
noncomputable section
set_option autoImplicit false
namespace WP.Coefficients.MZ

open Finset

private theorem product_bound (P : PsiTheory) (g : ℕ)
    (ih : ∀ j < g, 2 ≤ j → U P j 2 ≤ 40 * factor j * U P (j - 1) 2)
    (j m : ℕ) (hj : 1 ≤ j) (hm : j ≤ m) (he : j + m ≤ g) :
    U P j 2 * U P m 2 ≤ 21/10 * U P (j+m-1) 2 := by
  induction j with
  | zero => omega
  | succ j inner =>
    by_cases hz : j = 0
    · rw [hz, show 0+1+m-1=m by omega]
      exact mul_le_mul_of_nonneg_right (genus_one P) (u_nonneg P m 2 (by decide))
    have hj' : 2 ≤ j+1 := by omega
    have hg' : 2 ≤ j+m := by omega
    have hup := ih (j+1) (by omega) hj'
    rw [Nat.add_sub_cancel] at hup
    have ulo := (two_step P hg').1
    have hr : 40 * factor (j+1) ≤ 12 * factor (j+m) := by
      linarith only [factor_growth hj' (show 2 * (j+1) ≤ j+m+1 by omega)]
    have hi := inner (by omega) (by omega) (by omega)
    rw [show j+1+m-1 = j+m by omega]
    calc
      _ ≤ (40 * factor (j+1) * U P j 2) * U P m 2 :=
        mul_le_mul_of_nonneg_right hup (u_nonneg P m 2 (by decide))
      _ = 40 * factor (j+1) * (U P j 2 * U P m 2) := mul_assoc _ _ _
      _ ≤ 12 * factor (j+m) * (21/10 * U P (j+m-1) 2) :=
        mul_le_mul hr hi (mul_nonneg (u_nonneg P j 2 (by decide))
          (u_nonneg P m 2 (by decide))) (mul_nonneg (by norm_num) (factor_pos hg').le)
      _ ≤ _ := by linarith only [ulo]

private theorem term_two (P : PsiTheory) {g : ℕ}
    (ih : ∀ j < g, 2 ≤ j → U P j 2 ≤ 40 * factor j * U P (j - 1) 2)
    {j : ℕ} (hj : j ≤ g) :
    U P j 2 * U P (g-j) 2 ≤ 21/10 * U P (g-1) 2 := by
  have hz : U P 0 2 = 0 := normalized_unstable P 0 _ 0 (by simp [Stable])
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · rw [hz, zero_mul]
    exact mul_nonneg (by norm_num) (u_nonneg P _ _ (by decide))
  rcases Nat.eq_zero_or_pos (g-j) with hm|hm
  · rw [hm, hz, mul_zero]
    exact mul_nonneg (by norm_num) (u_nonneg P _ _ (by decide))
  rcases le_total j (g-j) with hh|hh
  · simpa only [Nat.add_sub_of_le hj] using product_bound P g ih j (g-j) hj' hh (by omega)
  rw [mul_comm (U P j 2)]
  simpa only [Nat.sub_add_cancel hj] using product_bound P g ih (g-j) j hm hh (by omega)

theorem two_growth (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) :
    U P g 2 ≤ 40 * factor g * U P (g-1) 2 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    have hu := u_nonneg P (g-1) 2 (by decide)
    have ht : sep P g 2 ≤ (g+1:ℝ) * (21/10 * U P (g-1) 2) := by
      calc
        _ ≤ ∑ _ ∈ range (g+1), 21/10 * U P (g-1) 2 :=
          sum_le_sum fun _ hj => term_two P ih (mem_range_succ_iff.mp hj)
        _ = _ := by simp
    linarith only [ht, (two_step P hg).2, mul_le_mul_of_nonneg_right (factor_ge hg) hu,
      mul_nonneg (factor_pos hg).le hu]

private theorem one_to_two (P : PsiTheory) {n : ℕ} (hn : 1 ≤ n) :
    7 * (2*(n:ℝ)-1) * U P n 1 ≤ U P n 2 := by
  have hc : (complexity n 1 : ℝ) = 2*(n:ℝ)-1 := by
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast (show complexity n 1 + 1 = 2*n by unfold complexity; omega)
  rw [← hc]
  exact (cusp_bounds P hn (show Stable n 1 by unfold Stable; omega)).1

private theorem term_one (P : PsiTheory) {g j : ℕ} (hj : j ≤ g) :
    4 * (g+1:ℝ) * (U P j 1 * U P (g-j) 1) ≤ U P (g-1) 2 := by
  have hz : U P 0 1 = 0 := normalized_unstable P 0 _ 0 (by simp [Stable])
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · rw [hz, zero_mul, mul_zero]
    exact u_nonneg P _ _ (by decide)
  rcases Nat.eq_zero_or_pos (g-j) with hm|hm
  · rw [hm, hz, mul_zero, mul_zero]
    exact u_nonneg P _ _ (by decide)
  have hc : 12 * (g+1:ℝ) ≤ (7 * (2*(j:ℝ)-1)) * (7 * (2*((g-j:ℕ):ℝ)-1)) := by
    have ha : (1:ℝ) ≤ j := by exact_mod_cast hj'
    have hb : (1:ℝ) ≤ (g-j:ℕ) := by exact_mod_cast hm
    have he : (j:ℝ) + (g-j:ℕ) = g := by exact_mod_cast Nat.add_sub_of_le hj
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hu := u_nonneg P j 1 le_rfl
  have hv := u_nonneg P (g-j) 1 le_rfl
  have hprod := mul_le_mul (one_to_two P hj') (one_to_two P hm)
    (mul_nonneg (by have h : (1:ℝ) ≤ (g-j:ℕ) := by exact_mod_cast hm
                    linarith) hv) (u_nonneg P j 2 (by decide))
  have hs := term_two P (fun _ _ h => two_growth P h) hj
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hu hv), hprod, hs,
    u_nonneg P (g-1) 2 (by decide)]

theorem closed_nonneg (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) : 0 ≤ U P g 0 := by
  have hc := (two_cusps P (g := g) (p := 0) (n := g) (by omega)
    (by unfold Stable; omega) (by omega)).2
  exact nonneg_of_mul_nonneg_right ((u_nonneg P g 2 (by decide)).trans hc)
    (mul_pos (by norm_num) (factor_pos hg))

theorem separation_bound (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) :
    sep P g 1 ≤ 4 * U P g 0 := by
  have hs : 4 * sep P g 1 ≤ U P (g-1) 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < (g+1:ℝ) by positivity)).mp
    unfold sep
    rw [← mul_assoc, mul_comm (g+1:ℝ) 4, mul_sum]
    calc
      _ ≤ ∑ _ ∈ range (g+1), U P (g-1) 2 :=
        sum_le_sum fun _ hj => term_one P (mem_range_succ_iff.mp hj)
      _ = _ := by simp
  have ht := (two_step P hg).1.trans (two_cusps P (g := g) (p := 0) (n := g)
    (by omega) (by unfold Stable; omega) (by omega)).2
  have hr : 12 * U P (g-1) 2 ≤ 100 * U P g 0 := by
    apply (mul_le_mul_iff_right₀ (factor_pos hg)).mp
    linarith only [ht]
  linarith only [hs, hr, closed_nonneg P hg]

end WP.Coefficients.MZ
