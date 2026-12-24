import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixRawGeometry.LocalData

/-! BOTH directions of actual tree-edge/fold gluing inside the common full
prefix region. The actual terminal is retained; no cemetery is a real leaf. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.PrefixRawGeometry
open Common VertexRoot FirstCut HeadBlob RootForestEdges CyclicReroot
open WP.V5.Brownian.BC.Geometry

section Prefix
variable (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)

lemma actual_tree_glue (v u : OutsideVertices (.inl t) (spinePath w h)) (z q : Triangle) :
    TreeSideGlue (.inl t) (v.val,z) (u.val,q) ↔
      TreeSideGlue (.inr w) ((graftOutsideEquiv w t h T ht v).val,z)
        ((graftOutsideEquiv w t h T ht u).val,q) := by
  constructor
  · rintro ⟨a,b,j,k,s,hp,hx,hy⟩
    obtain ⟨hv,hz⟩ := Prod.mk.inj hx
    obtain ⟨hu,hq⟩ := Prod.mk.inj hy
    subst a
    subst b
    refine ⟨(graftOutsideEquiv w t h T ht v).val,(graftOutsideEquiv w t h T ht u).val,
      j,k,s,(actual_outside_paired w t h T ht v u j k).mp hp,Prod.ext rfl hz,?_⟩
    rw [actual_outside_centres w t h T ht v j,actual_outside_centres w t h T ht u k] at hq
    exact Prod.ext rfl hq
  · rintro ⟨a,b,j,k,s,hp,hx,hy⟩
    obtain ⟨hv,hz⟩ := Prod.mk.inj hx
    obtain ⟨hu,hq⟩ := Prod.mk.inj hy
    subst a
    subst b
    refine ⟨v.val,u.val,j,k,s,(actual_outside_paired w t h T ht v u j k).mpr hp,Prod.ext rfl hz,?_⟩
    rw [actual_outside_centres w t h T ht v j,actual_outside_centres w t h T ht u k]
    exact Prod.ext rfl hq

lemma actual_fold_glue (v u : OutsideVertices (.inl t) (spinePath w h)) (z q : Triangle) :
    FoldSideGlue (.inl t) (v.val,z) (u.val,q) ↔
      FoldSideGlue (.inr w) ((graftOutsideEquiv w t h T ht v).val,z)
        ((graftOutsideEquiv w t h T ht u).val,q) := by
  rw [FiniteChainCompletion.fold_at,FiniteChainCompletion.fold_at,
    ←actual_outside_vertex_equality w t h T ht v u]
  simp only [IsLeaf,(graftOutsideEquiv_data w t h T ht v).1]

lemma actual_symmetric_glue (x y : OutsideRaw (.inl t) (spinePath w h)) :
    (GluePair (.inl t) (rawInclusion _ _ x) (rawInclusion _ _ y) ∨
      GluePair (.inl t) (rawInclusion _ _ y) (rawInclusion _ _ x)) ↔
      (GluePair (.inr w) (rawInclusion _ _ (rawEquiv w t h T ht x)) (rawInclusion _ _ (rawEquiv w t h T ht y)) ∨
        GluePair (.inr w) (rawInclusion _ _ (rawEquiv w t h T ht y)) (rawInclusion _ _ (rawEquiv w t h T ht x))) := by
  obtain ⟨v,z⟩ := x
  obtain ⟨u,q⟩ := y
  change (GluePair (.inl t) (v.val,z) (u.val,q) ∨ GluePair (.inl t) (u.val,q) (v.val,z)) ↔ _
  rw [symmetric_gluePair_iff,symmetric_gluePair_iff,
    actual_tree_glue w t h T ht,actual_fold_glue w t h T ht,actual_fold_glue w t h T ht]
  rfl

lemma actual_link (x y : OutsideRaw (.inl t) (spinePath w h)) :
    linkCost (.inl t) (rawInclusion _ _ x) (rawInclusion _ _ y)=
      linkCost (.inr w) (rawInclusion _ _ (rawEquiv w t h T ht x)) (rawInclusion _ _ (rawEquiv w t h T ht y)) := by
  classical
  have hg := actual_symmetric_glue w t h T ht x y
  unfold linkCost
  rw [if_congr hg rfl rfl]
  have he := actual_outside_vertex_equality w t h T ht x.1 y.1
  change (if _ then 0 else if x.1.val=y.1.val then edist x.2.val y.2.val else ∞)=_
  simp only [he]
  rfl

end Prefix
end WP.V5.Brownian.BC.PrefixRawGeometry
