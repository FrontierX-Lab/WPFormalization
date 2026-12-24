import Papers.WP.Proof.Coefficients.MZSeparation
import Papers.WP.Proof.Marked.QuadraticProfile
import Papers.WP.Proof.Volumes.FirstCorrection.ZeroKernelWeightMoments

/-! The exact number of children of a one-marking term and the first two
zero-parameter kernel moments give the uniform difference with its constant. -/
noncomputable section
set_option autoImplicit false
namespace WP.Coefficients.MZ

open Finset WP.Analysis

private theorem child_bound (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (t : ℕ) :
    normalizedChildren P g t [] 0 ≤
      ((t-1:ℕ):ℝ) / 2 * (U P (g-1) 2 + 4 * U P g 0) := by
  have hsplit (u : ℕ) :
      (∑ j ∈ range (g+1), ∑ I ∈ (range ([] : List ℤ).length).powerset,
        normInt P j ((u : ℤ) :: selected [] I) 0 *
        normInt P (g-j) (((t:ℤ)-2-u) :: selected [] ((range ([] : List ℤ).length) \ I)) 0)
          ≤ 4 * U P g 0 := by
    refine le_trans ?_ (separation_bound P hg)
    simpa [sep, U] using zero_profile_split_sum P g [] u t 0 hzero
  have hhandle (u : ℕ) : normInt P (g-1) [(u:ℤ), (t:ℤ)-2-u] 0 ≤ U P (g-1) 2 :=
    normInt_le_all_zero P (g-1) [(u:ℤ), (t:ℤ)-2-u] (by simp) 0 hzero
  rw [normalizedChildren_as_normInt, ite_eq_right (by omega : g ≠ 0)]
  simp only [List.length_nil, range_zero, sum_empty, zero_add]
  rw [mul_add]
  apply add_le_add
  · have hh := sum_le_sum (s := range (t-1)) (fun u _ => hhandle u)
    rw [sum_const, card_range, nsmul_eq_mul] at hh
    linarith only [hh]
  · have hh := sum_le_sum (s := range (t-1)) (fun u _ => hsplit u)
    simp only [List.length_nil, range_zero] at hh
    rw [sum_const, card_range, nsmul_eq_mul] at hh
    linarith only [hh]

private theorem weighted_count {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑ l ∈ range N, weight 0 l * (((k+l-1:ℕ):ℝ) / 2) ≤ k := by
  have hmass : ∑ l ∈ range N, weight 0 l ≤ 2 := by
    refine ((weight_hasSum_at_one 0 hzero).summable.sum_le_tsum (range N)
      (fun l _ => weight_nonneg 0 hzero l)).trans ?_
    rw [theta_sum_kernel_deriv 0 hzero, ← iteratedDeriv_one, barK_zero_jet_one]
    norm_num
  have hmoment : ∑ l ∈ range N, (l:ℝ) * weight 0 l ≤ 3/2 :=
    ((weight_first_moment_hasSum_at_one 0 hzero).summable.sum_le_tsum (range N)
      (fun l _ => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg 0 hzero l))).trans
        moment_one_zero_parameter.le
  have hkp : (1:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ = (((k:ℝ)-1) * (∑ l ∈ range N, weight 0 l) +
        (∑ l ∈ range N, (l:ℝ) * weight 0 l)) / 2 := by
      rw [mul_sum, ← sum_add_distrib, sum_div]
      apply sum_congr rfl
      intro l _
      rw [Nat.cast_sub (by omega : 1 ≤ k+l), Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := by linarith only [hmoment, mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hkp)]

theorem normalized_bound (P : PsiTheory) {g k : ℕ} (hg : 2 ≤ g)
    (hk : 1 ≤ k) (hN : k < 3 * g - 2) :
    0 ≤ normalized P g [k] 0 - normalized P g [k+1] 0 ∧
    normalized P g [k] 0 - normalized P g [k+1] 0 ≤
      k * (U P (g-1) 2 + 4 * U P g 0) := by
  constructor
  · exact sub_nonneg.mpr (normalized_cons_raise_le P g k [] (by simp [Stable]; omega) 0 hzero)
  rw [normalized_adjacent_degree_difference P g k [] 0 hzero
    (by simp [complexity]; omega) (by simp [dimension]; omega)]
  have hu := add_nonneg (u_nonneg P (g-1) 2 (by decide))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (closed_nonneg P hg))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weighted_count hk (deficit g [k]+1)) hu)
  rw [sum_mul]
  apply sum_le_sum
  intro l _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (child_bound P hg (k+l)) (weight_nonneg 0 hzero l)

end WP.Coefficients.MZ
