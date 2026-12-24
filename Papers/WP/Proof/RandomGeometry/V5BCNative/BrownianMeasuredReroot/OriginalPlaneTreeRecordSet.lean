import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReachPower

/-! Retain the addresses of the reachable records, not just their count.
A blocked entrance discards the residual forest at the current root. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

open _root_.Classical in
def records : Forest → ℤ → Bool → Finset Site
  | .nil, x, _ => if x = 0 then {([], 0)} else ∅
  | .node i l r, x, locked =>
    if 0 < x then (records l (offspring x i) (i == 1)).image leftSite ∪
      if passChild locked i x l then (records r x false).image rightSite else ∅
    else if x = 0 then {([], 0)} else ∅

theorem records_card (u : Forest) (x : ℤ) (locked : Bool) :
    (records u x locked).card ≤ candidate u x locked := by
  induction u generalizing x locked with
  | nil => by_cases h : x = 0 <;> simp [records, candidate, h]
  | node i l r hl hr =>
    by_cases h : 0 < x
    · rw [records, candidate, ite_eq_left h, ite_eq_left h]
      apply le_trans (Finset.card_union_le _ _)
      refine Nat.add_le_add (Finset.card_image_le.trans (hl _ _)) ?_
      split
      · exact Finset.card_image_le.trans (hr _ _)
      exact le_rfl
    by_cases h' : x = 0 <;> simp [records, candidate, h, h']

theorem record_mass :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧ p ≤ 1 ∧ ∀ x : ℤ, 0 ≤ x → ∀ F : Finset Forest,
      ∑ u ∈ F, treeWeight u * (records u x false).card ≤ M * spineFactor p x := by
  obtain ⟨M, p, hm, hp, hp', h⟩ := demand_power
  refine ⟨M, p, hm, hp, hp', ?_⟩
  intro x hx F
  let n := F.sup BinaryTree.numNodes + 1
  have ht : F ⊆ trees n := fun t ht =>
    mem_trees (Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) ht))
  refine le_trans ?_ (h _ hx n)
  refine le_trans (Finset.sum_le_sum (s := F) (fun t _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (records_card t x false)) (treeWeight_pos t).le)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg ht
    (fun t _ _ => mul_nonneg (treeWeight_pos t).le (Nat.cast_nonneg _))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
