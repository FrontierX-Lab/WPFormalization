import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefShortStep2

/-! Sum the paired estimates and remove the endpoint terms in both jet sums. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

section

variable {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m N : ℕ} {w : ℕ → ℝ}
    {B W : ℕ → ℕ → ℝ}

include L

theorem short_cross_B_total (hg : 24 ≤ g) (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w) (hb : CrossB T B g)
    {A : ℝ} (ha : crossU g * crossShape T g m ≤ A) :
    crossBMass g N w B ≤ 151 / 50 * crossM g * A := by
  refine (Finset.sum_le_sum (short_cross_B_pair L hg he hm hw hb)).trans ?_
  rw [← Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (by norm_num : 0 ≤ (151 / 50 : ℝ)) (crossM_nonneg g)))
  unfold crossM
  have hu := crossU_pos g
  exact le_of_eq (by field_simp)

theorem short_cross_W_total (hg : 24 ≤ g) (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w) (hu : CrossW T W g)
    {A : ℝ} (ha : crossU g * crossShape T g m ≤ A) :
    crossWMass g N w W ≤ 207 / 50 * crossT g * A := by
  refine (Finset.sum_le_sum (short_cross_W_pair L hg he hm hw hu)).trans ?_
  rw [← Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (by norm_num : 0 ≤ (207 / 50 : ℝ)) (crossT_nonneg g)))
  unfold crossT
  have ht := crossU_pos g
  exact le_of_eq (by field_simp)

end

open Progression

variable (P : PsiTheory) {g N : ℕ} {w : ℕ → ℝ}

theorem short_jetDB_middle (hg : 24 ≤ g) {i v : ℕ} (hi : 2 ≤ i) (hv : 2 ≤ v) :
    jetDB P g v i =
      ∑ h ∈ Finset.Icc 1 (g - 1), projectedB P h i * projectedD P (g - h) v := by
  unfold jetDB
  have hs : Finset.Icc 1 (g - 1) ⊆ Finset.range (g + 1) := by
    intro h hh
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  rw [← Finset.sum_subset hs (f := fun h => projectedD P h v * projectedB P (g - h) i)
    (by
      intro h hh hn
      rw [Finset.mem_range] at hh
      rw [Finset.mem_Icc] at hn
      rcases show h = 0 ∨ h = g by omega with rfl | he
      · rw [projectedD_excess P (g := 0) (i := v) (by omega), zero_mul]
      rw [projectedB_excess P (g := g - h) (i := i) (by omega), mul_zero])]
  have hr (h : ℕ) (hh : h ∈ Finset.Icc 1 (g - 1)) : g - h ∈ Finset.Icc 1 (g - 1) := by
    simp only [Finset.mem_Icc] at *
    omega
  have he (h : ℕ) (hh : h ∈ Finset.Icc 1 (g - 1)) : g - (g - h) = h := by
    rw [Finset.mem_Icc] at hh
    omega
  refine Finset.sum_nbij' (fun h => g - h) (fun h => g - h) hr hr he he fun h hh => ?_
  rw [he h hh, mul_comm]

theorem short_jetCC_middle (hg : 24 ≤ g) {i v : ℕ} (hi : 2 ≤ i) (hv : 2 ≤ v) :
    jetCC P g i v = ∑ h ∈ Finset.Icc 2 (g - 1),
      projectedC P (h - 1) i * projectedC P (g - h) v := by
  unfold jetCC
  have hs : Finset.Icc 1 (g - 2) ⊆ Finset.range g := by
    intro h hh
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  rw [← Finset.sum_subset hs
    (f := fun h => projectedC P h i * projectedC P (g - 1 - h) v) (by
      intro h hh hn
      rw [Finset.mem_range] at hh
      rw [Finset.mem_Icc] at hn
      rcases show h = 0 ∨ h = g - 1 by omega with rfl | he
      · rw [projectedC_excess P (g := 0) (i := i) (by omega), zero_mul]
      rw [projectedC_excess P (g := g - 1 - h) (i := v) (by omega), mul_zero])]
  refine Finset.sum_nbij' (fun h => h + 1) (fun h => h - 1) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro h hh
    simp only [Finset.mem_Icc] at *
  · omega
  · omega
  · omega
  · omega
  rw [Nat.add_sub_cancel, show g - (h + 1) = g - 1 - h by omega]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
