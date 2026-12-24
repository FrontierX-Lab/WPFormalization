import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepCount
import Batteries.Tactic.OpenPrivate

/-! Decomposition at the first child with an updated gap on the
left and an unchanged gap in the residual forest. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open private pairTree pairTree_inj from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineEvent

variable {U : ℤ} {P : Forest → Prop} {x g : ℤ}

private theorem tally_mass (hx : 0 < x) (hu : x < U) (P : Forest → Prop) (g : ℤ)
    (i : Fin 3) (l r : Forest) :
    treeWeight (.node i l r) * tally U P (.node i l r) x g =
      ((treeWeight l * tally U P l (offspring x i) (childGap g i)) * treeWeight r +
        markedMass (openChild x g i) l * (treeWeight r * tally U P r x g)) / 12 := by
  classical
  by_cases h : openChild x g i l <;>
    simp [node_weight, markedMass, tally, hx, hu, h] <;> ring

theorem loadAt_eqn (hx : 0 < x) (hu : x < U) (P : Forest → Prop) (n : ℕ) (g : ℤ) :
    loadAt U P (n + 1) x g =
      ((∑ i : Fin 3, loadAt U P n (offspring x i) (childGap g i)) *
        (∑ t ∈ trees n, treeWeight t) + permits n x g * loadAt U P n x g) / 12 := by
  have hn : (BinaryTree.nil : Forest) ∉ (Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree := by
    simp [pairTree]
  have he : trees (n + 1) =
      insert BinaryTree.nil ((Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree) := rfl
  have hz : treeWeight .nil * (tally U P .nil x g : ℝ) = 0 := by
    simp [tally, hx.ne']
  rw [loadAt, he, Finset.sum_insert hn, Finset.sum_image pairTree_inj.injOn, hz, zero_add,
    Finset.sum_product, permits, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_product]
  simp only [pairTree, tally_mass hx hu, loadAt, restrictedTotal, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

theorem loadAt_step (hx : 0 < x) (hu : x < U) (hg : 0 ≤ g) (P : Forest → Prop) (n : ℕ) :
    loadAt U P (n + 1) x g ≤
      ((loadAt U P n (x - 1) (max 0 (g - 1)) + loadAt U P n x g +
        loadAt U P n (x + 1) (g + 1)) * 2 + permits n x g * loadAt U P n x g) / 12 := by
  have hw : (∑ t ∈ trees n, treeWeight t) ≤ 2 := by
    rw [← treeWeight_sum.tsum_eq]
    exact treeWeight_sum.summable.sum_le_tsum _ (fun t _ => (treeWeight_pos _).le)
  obtain ⟨hl, hc, hr⟩ := childGap_steps hg
  rw [loadAt_eqn hx hu, Fin.sum_univ_three, hl, hc, hr]
  simp only [offspring, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, add_zero, add_sub_cancel_right, show x + 2 - 1 = x + 1 by omega]
  refine div_le_div_of_nonneg_right (add_le_add_left ?_ _) (by norm_num)
  exact mul_le_mul_of_nonneg_left hw (add_nonneg
    (add_nonneg (loadAt_nonneg _ _ _ _ _) (loadAt_nonneg _ _ _ _ _)) (loadAt_nonneg _ _ _ _ _))

theorem loadAt_crude {W : ℝ} (hw : 0 ≤ W) (ht : ∀ n, restrictedTotal P n ≤ W)
    (U : ℤ) (n : ℕ) (hx : 0 ≤ x) (hg : 0 ≤ g) : loadAt U P n x g ≤ W := by
  induction n generalizing x g with
  | zero => simpa [loadAt, trees] using hw
  | succ n ih =>
    rcases hx.eq_or_lt with rfl | hx
    · exact (loadAt_zero _ _ _ _).trans_le (ht _)
    rcases lt_or_ge x U with hu | hu
    · refine (loadAt_step hx hu hg _ _).trans ?_
      have hh := mul_le_mul (permits_le n x g) (ih hx.le hg)
        (loadAt_nonneg _ _ _ _ _) (by norm_num)
      linarith only [hh, ih (x := x - 1) (by omega) (le_max_left 0 (g - 1)), ih hx.le hg,
        ih (x := x + 1) (g := g + 1) (by omega) (by omega)]
    exact (loadAt_top hx hu _ _ _).trans_le hw

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
