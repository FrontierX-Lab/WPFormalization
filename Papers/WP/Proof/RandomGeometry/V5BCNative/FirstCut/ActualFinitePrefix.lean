import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.FiniteGraft

/-! Exact surviving-original-mark reconstruction. Cemetery is handled by the
original algorithm; no artificial nil is substituted for its residual tree. -/
noncomputable section
namespace WP.V5.Brownian.BC.FirstCut
open Common Common.Followup WP.V5.Brownian.BC.Geometry

lemma decompositionTip_embed (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
    (j : Fin t.numLeaves) :
    WP.V5.BC.decompositionTip c.depth (c.plug t) ⟨(⟨c,rfl⟩,t),rfl⟩ j = c.embedTip t j := by
  apply Fin.ext
  rw [WP.V5.BC.decompositionTip_val,WP.V5.BC.PrefixContext.embedTip_val]

theorem actual_decomposition_prefixCode (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
    (x : Coordinates (c.plug t)) (j : Fin t.numLeaves) :
    actualPrefixCode c.depth ⟨c.plug t,(x,c.embedTip t j)⟩ =
      Sum.inr (unpackPrefix c (WP.V5.BC.splitContext c t x).1) := by
  rw [actualPrefixCode,WP.V5.BC.fullPrefixCode,←decompositionTip_embed c t j,
    WP.V5.BC.prefixCode_decomposition]
  rfl

/-- The live event of the actual marked tree supplies a literal whole
residual child T. N−M is its NONROOT size, hence strictly positive. -/
theorem actual_live_prefix_reconstruction (h : ℕ) (q : MarkedFiniteTree) (p : PrefixData h)
    (hp : actualPrefixCode h q = Sum.inr p) :
    ∃ T : AngleTree, decode q.1 q.2.1 = graftPrefix h p T ∧
      T.numLeaves = q.1.numLeaves-prefixMass h p ∧
      0 < T.numLeaves ∧ prefixMass h p < q.1.numLeaves := by
  classical
  rcases q with ⟨S,x,i⟩
  have hi : WP.V5.BC.markedPrefix h S i ≠ none := by
    intro hc
    have he : actualPrefixCode h ⟨S,(x,i)⟩ = Sum.inl () := by
      rw [actualPrefixCode,WP.V5.BC.fullPrefixCode,WP.V5.BC.prefixCode_cemetery h S x i hc]
      rfl
    rw [hp] at he
    cases he
  have hrange : i ∈ Set.range (fun d : Σ d : WP.V5.BC.PrefixDecomposition h S,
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
  refine ⟨decode t (WP.V5.BC.splitContext c t x).2, actual_decomposed_tree c t x,
    actual_residual_nonroot_count c t x, BinaryTree.numLeaves_pos _, ?_⟩
  have hpos := BinaryTree.numLeaves_pos (decode t (WP.V5.BC.splitContext c t x).2)
  rw [actual_residual_nonroot_count c t x] at hpos
  exact Nat.sub_pos_iff_lt.mp hpos

end WP.V5.Brownian.BC.FirstCut
