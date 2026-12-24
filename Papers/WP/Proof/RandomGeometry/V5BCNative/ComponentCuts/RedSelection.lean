import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPatch.Patch

noncomputable section
namespace WP.V5.Brownian.BC.ComponentCuts
open WP.V5.Brownian.BC.Geometry Common VertexRoot ComponentPruning ComponentPatch

theorem redLeafAt_positive (c : CroppedTree) : ∀ i, redLeafAt c i → 0<retainedRedLeaves c := by
  induction c with
  | redLeaf => intro i hi; exact Nat.zero_lt_one
  | blackLeaf t => intro i hi; exact False.elim hi
  | cubic ab l r hl hr =>
    intro i hi
    change 0<retainedRedLeaves l+retainedRedLeaves r
    cases i with
    | inl i => have h := hl i hi; omega
    | inr i => have h := hr i hi; omega

theorem firstRed_complete (c : CroppedTree) : retainedRedLeaves c≤1 →
    ∀ i, redLeafAt c i → firstRed c=some i := by
  induction c with
  | redLeaf => intro hc i hi; cases i; rfl
  | blackLeaf t => intro hc i hi; exact False.elim hi
  | cubic ab l r hl hr =>
    intro hc i hi
    change retainedRedLeaves l+retainedRedLeaves r≤1 at hc
    cases i with
    | inl i =>
      have hb : retainedRedLeaves l≤1 := by omega
      have hL := hl hb i hi
      change (match firstRed l with | some j => some (Sum.inl j) | none => (firstRed r).map Sum.inr)=some (Sum.inl i)
      rw [hL]
    | inr i =>
      have hp := redLeafAt_positive r i hi
      have hz : retainedRedLeaves l=0 := by omega
      have hL := (firstRed_none_iff l).mpr hz
      have hb : retainedRedLeaves r≤1 := by omega
      have hR := hr hb i hi
      change (match firstRed l with | some j => some (Sum.inl j) | none => (firstRed r).map Sum.inr)=some (Sum.inr i)
      rw [hL,hR]
      rfl

theorem firstRed_eq_iff (c : CroppedTree) (hc : retainedRedLeaves c≤1) (i : LeafNodeIndex (skeletonCell c).1) :
    firstRed c=some i ↔ redLeafAt c i := ⟨firstRed_sound c i,firstRed_complete c hc i⟩

end WP.V5.Brownian.BC.ComponentCuts
