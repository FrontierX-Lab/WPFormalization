import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.UnmarkedRootGraftFibre

/-! A strict ordinary Budd–Curien tree has one physical root crop. Every
actual black child has strictly fewer original leaves, giving the decreasing
size for its lexicographic exploration. -/

noncomputable section

set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot ComponentPruning
open WP.V5.Brownian.BC.Geometry

/-- The original measurable root cells identify exactly one graft index
on each strict ordinary half-type tree, including the one-leaf tree. -/
theorem actualOrdinaryFiniteGraftFibre_existsUnique (t : Shape) (y : Coordinates t)
    (hy : StrictAdmissible halfType.val t y) : ∃! a, y ∈ ordinaryFiniteGraftFibre t a := by
  obtain ⟨a, ha⟩ := actualOrdinaryFiniteGraftFibre_cover t y hy
  exact ⟨a, ha, fun b hb => Classical.byContradiction fun h =>
    (Set.disjoint_left.mp (ordinaryFiniteGraftFibre_disjoint t h)) hb ha⟩

/-- The real retained crop has a strictly smaller branch at each black
port. A nil crop has its one outgoing red leaf and has no black children. -/
theorem ordinaryFiniteGraftFibre_blackChild_numLeaves_lt (t : Shape) (y : Coordinates t)
    (a : OrdinaryFiniteGraftIndex t) (ha : y ∈ ordinaryFiniteGraftFibre t a)
    (j : LeafNodeIndex a.val.skeleton) (hj : a.val.red ≠ some j) :
    (a.val.children j).numLeaves < t.numLeaves := by
  classical
  let s := a.val.skeleton
  have hLeafEq : t.numLeaves = ∑ i, (a.val.children i).numLeaves := by
    exact (congrArg BinaryTree.numLeaves a.property).symm.trans (graftLeafShapes_numLeaves _ _)
  have hRoot : BlobPatchCell ⟨s, a.val.red.map Sum.inr⟩ (splitOrdinaryFiniteGraft t a y).1 :=
    ha.1
  have hN : 1 < s.numLeaves := by
    obtain ⟨⟨s', red, kids, hRed⟩, hFull⟩ := a
    dsimp [s] at hRoot ⊢
    cases s' with
    | nil =>
      cases j
      cases red with
      | none =>
        have hSize := hRoot.2.1
        rw [associatedCount_eq] at hSize
        simp [redBit] at hSize
      | some r => cases r; exact (hj rfl).elim
    | node u l r =>
      change 1 < l.numLeaves + r.numLeaves
      have hl := l.numLeaves_pos
      have hr := r.numLeaves_pos
      omega
  have hOther : ∃ i : LeafNodeIndex s, i ≠ j := by
    by_contra! hOnly
    have hSub : Subsingleton (LeafNodeIndex s) := ⟨fun i k => (hOnly i).trans (hOnly k).symm⟩
    have hCard : Fintype.card (LeafNodeIndex s) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hSub
    rw [Fintype.card_congr (leafNodeOrder s), Fintype.card_fin] at hCard
    exact (not_le_of_gt hN) hCard
  obtain ⟨i, hi⟩ := hOther
  have hSum : (a.val.children i).numLeaves + (a.val.children j).numLeaves ≤ t.numLeaves := by
    rw [hLeafEq]
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({i, j} : Finset (LeafNodeIndex s)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun k _ _ => Nat.zero_le (a.val.children k).numLeaves)
    rwa [Finset.sum_pair hi] at h
  have hiPos := (a.val.children i).numLeaves_pos
  omega

end WP.V5.Brownian.BC.OrdinaryOffspring
