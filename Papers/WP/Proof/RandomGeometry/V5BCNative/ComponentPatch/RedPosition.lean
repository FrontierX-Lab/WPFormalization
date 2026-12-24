import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Crop
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchIndices

/-! The retained original red leaf has a literal position among the SAME
skeleton leaves. Selection uses the original left/right order. The incoming
root port is kept separate. This does not postulate global blob extraction. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentPatch
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning

def skeletonCell (c : CroppedTree) : FiniteTree := packAngleTree (skeleton c)

def firstRed : (c : CroppedTree) → Option (LeafNodeIndex (skeletonCell c).1) :=
  CroppedTree.rec (some ()) (fun _ => none) (fun _ _ _ L R =>
    match L with
    | some i => some (Sum.inl i)
    | none => R.map Sum.inr)

theorem firstRed_none_iff (c : CroppedTree) : firstRed c=none ↔ retainedRedLeaves c=0 := by
  induction c with
  | redLeaf => simp [firstRed,retainedRedLeaves]
  | blackLeaf t => simp [firstRed,retainedRedLeaves]
  | cubic ab l r hl hr =>
    change (match firstRed l with
      | some i => some (Sum.inl i)
      | none => (firstRed r).map Sum.inr)=none ↔
      retainedRedLeaves l+retainedRedLeaves r=0
    cases hL : firstRed l with
    | none => simp only [hL,Option.map_eq_none_iff]; exact hr.trans (by simpa [hl.mp hL])
    | some i =>
      simp only [hL,Option.some_ne_none,false_iff,Nat.add_eq_zero_iff,not_and]
      intro h
      have hh := hl.mpr h
      rw [hL] at hh
      cases hh

theorem firstRed_count (c : CroppedTree) (h : retainedRedLeaves c≤1) :
    (if (firstRed c).isSome then 1 else 0)=retainedRedLeaves c := by
  cases he : firstRed c with
  | none => simpa only [he,Option.isSome_none,Bool.false_eq_true,ite_false] using
      (firstRed_none_iff c).mp he |>.symm
  | some i =>
    have hn : retainedRedLeaves c≠0 := by
      intro hz
      have hh := (firstRed_none_iff c).mpr hz
      rw [he] at hh
      cases hh
    simp only [he,Option.isSome_some,ite_true]
    omega

theorem skeletonCell_cubics (c : CroppedTree) :
    (skeletonCell c).1.numNodes=retainedCubics c := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => rfl
  | cubic ab l r hl hr =>
    change (skeletonCell l).1.numNodes+(skeletonCell r).1.numNodes+1=
      1+retainedCubics l+retainedCubics r
    omega

theorem skeletonCell_leaf_count (c : CroppedTree) :
    (skeletonCell c).1.numLeaves=retainedCubics c+1 := by
  rw [BinaryTree.numLeaves_eq_numNodes_succ,skeletonCell_cubics]

def redLeafAt : (c : CroppedTree) → LeafNodeIndex (skeletonCell c).1 → Prop :=
  CroppedTree.rec (fun _ => True) (fun _ _ => False)
    (fun _ _ _ L R => Sum.elim L R)

theorem firstRed_sound (c : CroppedTree) : ∀ i,
    firstRed c=some i → redLeafAt c i := by
  induction c with
  | redLeaf => intro i hi; trivial
  | blackLeaf t => intro i hi; cases hi
  | cubic ab l r hl hr =>
    intro i hi
    change (match firstRed l with
      | some j => some (Sum.inl j)
      | none => (firstRed r).map Sum.inr)=some i at hi
    cases hL : firstRed l with
    | none =>
      rw [hL] at hi
      cases hR : firstRed r with
      | none =>
        rw [hR] at hi
        cases hi
      | some j =>
        rw [hR] at hi
        have he : Sum.inr j=i := Option.some.inj hi
        subst i
        exact hr j hR
    | some j =>
      rw [hL] at hi
      have he : Sum.inl j=i := Option.some.inj hi
      subst i
      exact hl j hL

end WP.V5.Brownian.BC.ComponentPatch
