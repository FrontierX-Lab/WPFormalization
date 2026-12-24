import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedFiniteChild.Actual

/-! Literal leaf conservation at every frontier address of a finite skeleton.
No forest law or geometric decoding hypothesis is used. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedFiniteChild
open Common VertexRoot CyclicReroot RootPatchUniqueness
open WP.V5.Brownian.BC.Geometry

/-- If each cubic address of a finite skeleton is present in an actual tree,
then its full frontier subtrees partition that tree's non-root leaves. -/
theorem frontier_subtrees_leafsum (s : Shape) (T : AngleTree)
    (f : LeafNodeIndex s → AngleTree)
    (hc : ∀ c : CubicIndex s,∃ ab,
      cubicObservation T (nodeAddress s (embedCubicNode s c))=some ab)
    (hf : ∀ j : LeafNodeIndex s,
      treeAfter T (nodeAddress s (embedLeafNode s j))=some (f j)) :
    T.numLeaves=∑ j : LeafNodeIndex s,(f j).numLeaves := by
  induction s generalizing T with
  | nil =>
    have he : T=f () := Option.some.inj (hf ())
    rw [he]
    change (f ()).numLeaves=∑ j : Unit,(f j).numLeaves
    simp only [Fintype.sum_unique]
  | node u l r hl hr =>
    cases u
    obtain ⟨ab,hab⟩ := hc (Sum.inl ())
    cases T with
    | nil => cases hab
    | node cd L R =>
      have hcL : ∀ c : CubicIndex l,∃ ab,
          cubicObservation L (nodeAddress l (embedCubicNode l c))=some ab :=
        fun c => hc (Sum.inr (Sum.inl c))
      have hcR : ∀ c : CubicIndex r,∃ ab,
          cubicObservation R (nodeAddress r (embedCubicNode r c))=some ab :=
        fun c => hc (Sum.inr (Sum.inr c))
      have hfL : ∀ j : LeafNodeIndex l,
          treeAfter L (nodeAddress l (embedLeafNode l j))=some (f (Sum.inl j)) :=
        fun j => hf (Sum.inl j)
      have hfR : ∀ j : LeafNodeIndex r,
          treeAfter R (nodeAddress r (embedLeafNode r j))=some (f (Sum.inr j)) :=
        fun j => hf (Sum.inr j)
      change L.numLeaves+R.numLeaves=∑ j : LeafNodeIndex l ⊕ LeafNodeIndex r,(f j).numLeaves
      rw [Fintype.sum_sum_type,hl L _ hcL hfL,hr R _ hcR hfR]
      rfl

end WP.V5.Brownian.BC.SelectedFiniteChild
