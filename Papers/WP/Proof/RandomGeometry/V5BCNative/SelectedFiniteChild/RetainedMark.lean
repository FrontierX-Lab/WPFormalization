import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedFiniteChild.Subtree

/-! The retained mark is the ORIGINAL markedPrefix output; it is not a
new independent uniform tip or a mark chosen from a limiting law. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedFiniteChild
open Common Common.Followup FirstCut
open WP.V5.Brownian.BC.Geometry

/-- Exact context/coordinates/mark witness of the existing live algorithm.
It keeps the original embedded tip and actual markedPrefix output. -/
theorem actual_live_retained_mark (h : ℕ) (q : MarkedFiniteTree) (p : PrefixData h)
    (hp : actualPrefixCode h q=Sum.inr p) :
    ∃ (c : WP.V5.BC.PrefixContext Unit) (t : Shape) (x : Coordinates (c.plug t)) (j : Fin t.numLeaves),
      c.depth=h ∧ q=⟨c.plug t,(x,c.embedTip t j)⟩ ∧
      WP.V5.BC.markedPrefix h q.1 q.2.2=some (c,⟨t,j⟩) ∧
      decode q.1 q.2.1=graftPrefix h p (decode t (WP.V5.BC.splitContext c t x).2) ∧
      t.numLeaves=q.1.numLeaves-prefixMass h p ∧ 0<t.numLeaves := by
  classical
  rcases q with ⟨S,x,i⟩
  have hi : WP.V5.BC.markedPrefix h S i≠none := by
    intro hc
    have he : actualPrefixCode h ⟨S,(x,i)⟩=Sum.inl () := by
      rw [actualPrefixCode,WP.V5.BC.fullPrefixCode,WP.V5.BC.prefixCode_cemetery h S x i hc]
      rfl
    rw [hp] at he
    cases he
  have hrange : i∈Set.range (fun d : Σ d : WP.V5.BC.PrefixDecomposition h S,
      Fin d.val.2.numLeaves => WP.V5.BC.decompositionTip h S d.1 d.2) := by
    rw [WP.V5.BC.range_decompositionTip]
    exact hi
  obtain ⟨⟨d,j⟩,rfl⟩ := hrange
  rcases d with ⟨⟨⟨c,hc⟩,t⟩,rfl⟩
  subst h
  dsimp only at hp ⊢
  rw [decompositionTip_embed,actual_decomposition_prefixCode] at hp
  have he := Sum.inr.inj hp
  subst p
  rw [decompositionTip_embed]
  refine ⟨c,t,x,j,rfl,rfl,WP.V5.BC.markedPrefix_embed c t j,
    actual_decomposed_tree c t x,?_,BinaryTree.numLeaves_pos t⟩
  have hs := actual_residual_nonroot_count c t x
  rwa [native_decode_legacy,WP.V5.BC.decode_numLeaves] at hs

end WP.V5.Brownian.BC.SelectedFiniteChild
