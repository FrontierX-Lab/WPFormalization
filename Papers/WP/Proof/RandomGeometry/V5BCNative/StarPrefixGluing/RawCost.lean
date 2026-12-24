import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixGluing.Paired

/-! Actual folds/tree gluings and ALL chain costs on BOTH genuine full-q
common star regions. No global ball or law identity is assumed. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarPrefixGluing
open Common VertexRoot FirstCut HeadBlob RootForestEdges RootForestGeometry StarPrefixCarrier
open WP.V5.Brownian.BC.Geometry

abbrev CommonRaw (d : InfiniteStarSeed) (c : Code) (a : List Bool) := Carrier d c a × Triangle

def rawInclusion (d : InfiniteStarSeed) (c : Code) (a : List Bool) :
    CommonRaw d c a → GraftRawPoint (starData d c) := fun x => (embed d c a x.1,x.2)

def rawEquiv (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T) :
    CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) ≃
      CommonRaw d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) :=
  Equiv.prodCongr (carrierEquiv d t h T ht) (Equiv.refl _)

lemma tree_at (g : GraftedData) (v u : GraftVertex g) (z q : Triangle) :
    graftTreeGlue g (v,z) (u,q) ↔ ∃ (j k : Fin 3) (s : ℝ),
      graftPaired g v j u k ∧ z=triangleSide j s ∧
        q=triangleSide k (graftCentre g v j+graftCentre g u k-s) := by
  constructor
  · rintro ⟨a,b,j,k,s,hp,hx,hy⟩
    obtain ⟨hv,hz⟩ := Prod.mk.inj hx
    obtain ⟨hu,hq⟩ := Prod.mk.inj hy
    subst a;subst b
    exact ⟨j,k,s,hp,hz,hq⟩
  · rintro ⟨j,k,s,hp,hz,hq⟩
    exact ⟨v,u,j,k,s,hp,Prod.ext rfl hz,Prod.ext rfl hq⟩

lemma fold_at (g : GraftedData) (v u : GraftVertex g) (z q : Triangle) :
    graftFoldGlue g (v,z) (u,q) ↔ v=u ∧ ∃ s : ℝ,
      graftLeaf g v ∧ z=triangleSide 1 s ∧ q=triangleSide 2 (-s) := by
  constructor
  · rintro ⟨a,s,hl,hx,hy⟩
    obtain ⟨hv,hz⟩ := Prod.mk.inj hx
    obtain ⟨hu,hq⟩ := Prod.mk.inj hy
    subst a
    exact ⟨hu.symm,s,hl,hz,hq⟩
  · rintro ⟨rfl,s,hl,hz,hq⟩
    exact ⟨v,s,hl,Prod.ext rfl hz,Prod.ext rfl hq⟩

section Prefix
variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

lemma actual_vertex_equality
    (v u : Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
    embed _ _ _ v=embed _ _ _ u ↔
      embed _ _ _ (carrierEquiv d t h T ht v)=embed _ _ _ (carrierEquiv d t h T ht u) := by
  constructor
  · intro he
    exact congrArg (fun x => embed _ _ _ (carrierEquiv d t h T ht x)) (embed_injective _ _ _ he)
  · intro he
    exact congrArg (embed _ _ _) ((carrierEquiv d t h T ht).injective (embed_injective _ _ _ he))

lemma actual_tree_glue
    (v u : Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (z q : Triangle) :
    graftTreeGlue (starData d (finiteChildCode t)) (embed _ _ _ v,z) (embed _ _ _ u,q) ↔
      graftTreeGlue (infiniteGraftedData d)
        (embed _ _ _ (carrierEquiv d t h T ht v),z)
        (embed _ _ _ (carrierEquiv d t h T ht u),q) := by
  erw [tree_at,tree_at]
  simp only [actual_common_paired d t h T ht,actual_common_centres d t h T ht]

lemma actual_fold_glue
    (v u : Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (z q : Triangle) :
    graftFoldGlue (starData d (finiteChildCode t)) (embed _ _ _ v,z) (embed _ _ _ u,q) ↔
      graftFoldGlue (infiniteGraftedData d)
        (embed _ _ _ (carrierEquiv d t h T ht v),z)
        (embed _ _ _ (carrierEquiv d t h T ht u),q) := by
  erw [fold_at,fold_at,←actual_vertex_equality d t h T ht]
  simp only [actual_common_leaf d t h T ht]

lemma actual_symmetric_glue
    (x y : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
    (graftedGluePair (starData d (finiteChildCode t)) (rawInclusion _ _ _ x) (rawInclusion _ _ _ y) ∨
      graftedGluePair (starData d (finiteChildCode t)) (rawInclusion _ _ _ y) (rawInclusion _ _ _ x)) ↔
      (graftedGluePair (infiniteGraftedData d) (rawInclusion _ _ _ (rawEquiv d t h T ht x))
        (rawInclusion _ _ _ (rawEquiv d t h T ht y)) ∨
        graftedGluePair (infiniteGraftedData d) (rawInclusion _ _ _ (rawEquiv d t h T ht y))
          (rawInclusion _ _ _ (rawEquiv d t h T ht x))) := by
  obtain ⟨v,z⟩ := x
  obtain ⟨u,q⟩ := y
  erw [symmetric_graft_glue_iff,symmetric_graft_glue_iff]
  change (graftTreeGlue _ (embed _ _ _ v,z) (embed _ _ _ u,q) ∨
    graftFoldGlue _ (embed _ _ _ v,z) (embed _ _ _ u,q) ∨
    graftFoldGlue _ (embed _ _ _ u,q) (embed _ _ _ v,z)) ↔ _
  erw [actual_tree_glue d t h T ht,actual_fold_glue d t h T ht,actual_fold_glue d t h T ht]
  rfl

lemma actual_link
    (x y : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
    graftedLinkCost (starData d (finiteChildCode t)) (rawInclusion _ _ _ x) (rawInclusion _ _ _ y)=
      graftedLinkCost (infiniteGraftedData d) (rawInclusion _ _ _ (rawEquiv d t h T ht x))
        (rawInclusion _ _ _ (rawEquiv d t h T ht y)) := by
  classical
  have hg := actual_symmetric_glue d t h T ht x y
  have he : (rawInclusion _ _ _ x).1=(rawInclusion _ _ _ y).1 ↔
      (rawInclusion _ _ _ (rawEquiv d t h T ht x)).1=
        (rawInclusion _ _ _ (rawEquiv d t h T ht y)).1 := actual_vertex_equality d t h T ht x.1 y.1
  unfold graftedLinkCost
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem actual_common_star_chain_cost (n : ℕ)
    (p : Fin (n+1) → CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
    (∑ i : Fin n,graftedLinkCost (starData d (finiteChildCode t))
      (rawInclusion _ _ _ (p i.castSucc)) (rawInclusion _ _ _ (p i.succ)))=
    ∑ i : Fin n,graftedLinkCost (infiniteGraftedData d)
      (rawInclusion _ _ _ (rawEquiv d t h T ht (p i.castSucc)))
      (rawInclusion _ _ _ (rawEquiv d t h T ht (p i.succ))) :=
  Finset.sum_congr rfl fun i _ => actual_link d t h T ht (p i.castSucc) (p i.succ)

theorem actual_common_star_chain_inverse (n : ℕ)
    (p : Fin (n+1) → CommonRaw d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
    ∃ q : Fin (n+1) → CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h),
      (∀ i,rawEquiv d t h T ht (q i)=p i) ∧ (∀ i,(q i).2=(p i).2) ∧
      (∑ i : Fin n,graftedLinkCost (starData d (finiteChildCode t))
        (rawInclusion _ _ _ (q i.castSucc)) (rawInclusion _ _ _ (q i.succ)))=
        ∑ i : Fin n,graftedLinkCost (infiniteGraftedData d)
          (rawInclusion _ _ _ (p i.castSucc)) (rawInclusion _ _ _ (p i.succ)) := by
  let q := fun i => (rawEquiv d t h T ht).symm (p i)
  have he (i : Fin (n+1)) : rawEquiv d t h T ht (q i)=p i := (rawEquiv d t h T ht).apply_symm_apply _
  refine ⟨q,he,fun _ => rfl,?_⟩
  simpa only [he] using actual_common_star_chain_cost d t h T ht n q

end Prefix
end WP.V5.Brownian.BC.StarPrefixGluing
