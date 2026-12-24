import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReachCount
import Batteries.Tactic.OpenPrivate

/-! First-child decomposition of the weighted endpoint count. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open private pairTree pairTree_inj from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineEvent

variable {x : ℤ}

private theorem candidate_mass (hx : 0 < x) (locked : Bool)
    (i : Fin 3) (l r : Forest) :
    treeWeight (.node i l r) * candidate (.node i l r) x locked =
      ((treeWeight l * candidate l (offspring x i) (i == 1)) * treeWeight r +
        markedMass (passChild locked i x) l * (treeWeight r * candidate r x false)) / 12 := by
  classical
  by_cases h : passChild locked i x l <;>
    simp [node_weight, markedMass, candidate, hx, h] <;> ring

theorem demand_eqn (hx : 0 < x) (n : ℕ) (locked : Bool) :
    demand (n + 1) x locked =
      ((∑ i : Fin 3, demand n (offspring x i) (i == 1)) * (∑ t ∈ trees n, treeWeight t) +
        allowance n x locked * demand n x false) / 12 := by
  have hn : (BinaryTree.nil : Forest) ∉ (Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree := by
    simp [pairTree]
  have he : trees (n + 1) =
      insert BinaryTree.nil ((Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree) := rfl
  have hz : treeWeight .nil * (candidate .nil x locked : ℝ) = 0 := by
    simp [candidate, hx.ne']
  rw [demand, he, Finset.sum_insert hn, Finset.sum_image pairTree_inj.injOn, hz, zero_add,
    Finset.sum_product, allowance, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_product]
  simp only [pairTree, candidate_mass hx, demand, restrictedTotal, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

theorem demand_step (hx : 0 < x) (n : ℕ) (locked : Bool) :
    demand (n + 1) x locked ≤
      ((demand n (x - 1) false + demand n x true + demand n (x + 1) false) * 2 +
        allowance n x locked * demand n x false) / 12 := by
  have hw : (∑ t ∈ trees n, treeWeight t) ≤ 2 := by
    rw [← treeWeight_sum.tsum_eq]
    exact treeWeight_sum.summable.sum_le_tsum _ (fun t _ => (treeWeight_pos _).le)
  rw [demand_eqn hx, Fin.sum_univ_three]
  simp only [offspring, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, add_zero, add_sub_cancel_right, show x + 2 - 1 = x + 1 by omega]
  refine div_le_div_of_nonneg_right (add_le_add_left ?_ _) (by norm_num)
  exact mul_le_mul_of_nonneg_left hw (add_nonneg
    (add_nonneg (demand_nonneg _ _ _) (demand_nonneg _ _ _)) (demand_nonneg _ _ _))

theorem demand_crude (n : ℕ) (x : ℤ) (hx : 0 ≤ x) (locked : Bool) :
    demand n x locked ≤ 2 := by
  induction n generalizing x locked with
  | zero => simp [demand, trees]
  | succ n ih =>
    rcases hx.eq_or_lt with rfl | ht
    · exact demand_zero _ _
    refine (demand_step ht n locked).trans ?_
    have hh := mul_le_mul (allowance_le n x locked) (ih x hx false)
      (demand_nonneg _ _ _) (by norm_num)
    linarith only [hh, ih (x - 1) (by omega) false, ih x hx true, ih (x + 1) (by omega) false]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
