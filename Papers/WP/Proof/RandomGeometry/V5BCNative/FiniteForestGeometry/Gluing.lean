import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.LocalData
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalComplex.GlueRelation

/-! The full finite diagram carries EXACTLY the symmetric original tree
side identifications and folded leaves into the actual full graft formula. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace WP.V5.Brownian.BC.FiniteForestGeometry
open Common VertexRoot FiniteAnySidePriorProposal FiniteUniformRootMark
open WP.V5.Brownian.BC.Geometry CyclicReroot

def forestTreeGlue (d : FiniteForestSeed) (x y : GraftRawPoint (finiteGraftedData d)) : Prop :=
  ∃ (v w : GraftVertex (finiteGraftedData d)) (j k : Fin 3) (s : ℝ), forestPaired d v j w k ∧
    x=(v,triangleSide j s) ∧ y=(w,triangleSide k (forestCentre d v j+forestCentre d w k-s))

def forestFoldGlue (d : FiniteForestSeed) (x y : GraftRawPoint (finiteGraftedData d)) : Prop :=
  ∃ (v : GraftVertex (finiteGraftedData d)) (s : ℝ), forestLeaf d v ∧
    x=(v,triangleSide 1 s) ∧ y=(v,triangleSide 2 (-s))

lemma forestPaired_symm (d : FiniteForestSeed)
    (v w : GraftVertex (finiteGraftedData d)) (j k : Fin 3) :
    forestPaired d v j w k → forestPaired d w k v j := by
  rintro (⟨i,l,rfl,rfl,hp⟩ | ⟨p,a,b,rfl,rfl,hp⟩ |
    ⟨p,i,rfl,rfl,hk,hp⟩ | ⟨p,i,rfl,rfl,hj,hp⟩)
  · exact Or.inl ⟨l,i,rfl,rfl,hp.symm⟩
  · exact Or.inr (Or.inl ⟨p,b,a,rfl,rfl,hp.symm⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨p,i,rfl,rfl,hk,hp⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨p,i,rfl,rfl,hj,hp⟩))

lemma forestTreeGlue_symm (d : FiniteForestSeed) (x y : GraftRawPoint (finiteGraftedData d)) :
    forestTreeGlue d x y → forestTreeGlue d y x := by
  rintro ⟨v,w,j,k,s,hp,hx,hy⟩
  refine ⟨w,v,k,j,forestCentre d v j+forestCentre d w k-s,
    forestPaired_symm d v w j k hp,hy,?_⟩
  exact hx.trans (congrArg (fun a : ℝ => (v,triangleSide j a)) (by ring))

lemma forest_tree_glue_actual (d : FiniteForestSeed) (x y : GraftRawPoint (finiteGraftedData d))
    (h : forestTreeGlue d x y) :
    graftedGluePair (finiteGraftedData d) x y ∨ graftedGluePair (finiteGraftedData d) y x := by
  obtain ⟨v,w,j,k,s,hp,rfl,rfl⟩ := h
  rcases hp with ⟨i,l,rfl,rfl,hp⟩ | ⟨p,a,b,rfl,rfl,hp⟩ |
    ⟨p,i,rfl,rfl,hk,hp⟩ | ⟨p,i,rfl,rfl,hj,hp⟩
  · have hh := (symmetric_gluePair_iff (patchCode (finiteGraftedData d)) _ _).mpr
      (Or.inl ⟨patchVertex _ i,patchVertex _ l,j,k,s,hp,rfl,rfl⟩)
    rcases hh with hh | hh
    · exact Or.inl (Or.inl ⟨i,l,_,_,rfl,rfl,hh⟩)
    · exact Or.inr (Or.inl ⟨l,i,_,_,rfl,rfl,hh⟩)
  · have hh := (symmetric_gluePair_iff (.inl (d.2.2 p)) _ _).mpr
      (Or.inl ⟨a.val,b.val,j,k,s,hp,rfl,rfl⟩)
    rcases hh with hh | hh
    · exact Or.inl (Or.inr (Or.inl ⟨p,a,b,_,_,rfl,rfl,hh⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨p,b,a,_,_,rfl,rfl,hh⟩))
  · subst k
    exact Or.inl (Or.inr (Or.inr ⟨p,i,j,s,hp,rfl,rfl⟩))
  · subst j
    refine Or.inr (Or.inr (Or.inr ⟨p,i,k,forestCentre d (Sum.inr ⟨p,firstChildVertex (finiteGraftedData d) p⟩) 0+
      forestCentre d (Sum.inl i) k-s,hp,rfl,?_⟩))
    apply Prod.ext
    · rfl
    · apply congrArg (triangleSide 0)
      change s=vertexCentre (patchCode (finiteGraftedData d)) (patchVertex (finiteGraftedData d) i) k+
        vertexCentre (.inl (d.2.2 p)) (firstChildVertex (finiteGraftedData d) p).val 0-
        (vertexCentre (.inl (d.2.2 p)) (firstChildVertex (finiteGraftedData d) p).val 0+
          vertexCentre (patchCode (finiteGraftedData d)) (patchVertex (finiteGraftedData d) i) k-s)
      ring

lemma forest_fold_glue_actual (d : FiniteForestSeed) (x y : GraftRawPoint (finiteGraftedData d))
    (h : forestFoldGlue d x y) : graftedGluePair (finiteGraftedData d) x y := by
  obtain ⟨v,s,hv,rfl,rfl⟩ := h
  cases v with
  | inl i => exact Or.inl ⟨i,i,_,_,rfl,rfl,Or.inr ⟨patchVertex _ i,s,hv,rfl,rfl⟩⟩
  | inr v => exact Or.inr (Or.inl ⟨v.1,v.2,v.2,_,_,rfl,rfl,Or.inr ⟨v.2.val,s,hv,rfl,rfl⟩⟩)

lemma actual_graft_glue_normal (d : FiniteForestSeed) (x y : GraftRawPoint (finiteGraftedData d))
    (h : graftedGluePair (finiteGraftedData d) x y) :
    forestTreeGlue d x y ∨ forestFoldGlue d x y := by
  rcases h with ⟨i,l,z,q,hx,hy,hg⟩ | ⟨p,a,b,z,q,hx,hy,hg⟩ | ⟨p,i,k,s,hp,hx,hy⟩
  · rcases hg with ⟨v,w,j,k,s,hp,hz,hq⟩ | ⟨v,s,hv,hz,hq⟩
    · have hv := (Prod.mk.inj hz).1
      have hw := (Prod.mk.inj hq).1
      refine Or.inl ⟨Sum.inl i,Sum.inl l,j,k,s,
        Or.inl ⟨i,l,rfl,rfl,Or.inl (hv.symm ▸ hw.symm ▸ hp)⟩,?_,?_⟩
      · exact hx.trans (Prod.ext rfl (Prod.mk.inj hz).2)
      · exact hy.trans (Prod.ext rfl ((Prod.mk.inj hq).2.trans (by rw [←hv,←hw];rfl)))
    · have hv' := (Prod.mk.inj hz).1
      have hw' := (Prod.mk.inj hq).1
      have hil : i=l := (interiorGeometricVertex d.1 d.2.1.1).injective (hv'.trans hw'.symm)
      subst l
      have hLeaf : forestLeaf d (Sum.inl i) := by
        change IsLeaf (patchCode (finiteGraftedData d)) (patchVertex (finiteGraftedData d) i)
        exact hv'.symm ▸ hv
      exact Or.inr ⟨Sum.inl i,s,hLeaf,hx.trans (Prod.ext rfl (Prod.mk.inj hz).2),
        hy.trans (Prod.ext rfl (Prod.mk.inj hq).2)⟩
  · rcases hg with ⟨v,w,j,k,s,hp,hz,hq⟩ | ⟨v,s,hv,hz,hq⟩
    · have hv := (Prod.mk.inj hz).1
      have hw := (Prod.mk.inj hq).1
      refine Or.inl ⟨Sum.inr ⟨p,a⟩,Sum.inr ⟨p,b⟩,j,k,s,
        Or.inr (Or.inl ⟨p,a,b,rfl,rfl,Or.inl (hv.symm ▸ hw.symm ▸ hp)⟩),?_,?_⟩
      · exact hx.trans (Prod.ext rfl (Prod.mk.inj hz).2)
      · exact hy.trans (Prod.ext rfl ((Prod.mk.inj hq).2.trans (by rw [←hv,←hw];rfl)))
    · have hv' := (Prod.mk.inj hz).1
      have hw' := (Prod.mk.inj hq).1
      have hab : a=b := Subtype.ext (hv'.trans hw'.symm)
      subst b
      have hLeaf : forestLeaf d (Sum.inr ⟨p,a⟩) := by
        change IsLeaf (.inl (d.2.2 p)) a.val
        exact hv'.symm ▸ hv
      exact Or.inr ⟨Sum.inr ⟨p,a⟩,s,hLeaf,hx.trans (Prod.ext rfl (Prod.mk.inj hz).2),
        hy.trans (Prod.ext rfl (Prod.mk.inj hq).2)⟩
  · exact Or.inl ⟨Sum.inl i,Sum.inr ⟨p,firstChildVertex (finiteGraftedData d) p⟩,k,0,s,
      Or.inr (Or.inr (Or.inl ⟨p,i,rfl,rfl,rfl,hp⟩)),hx,hy⟩

lemma symmetric_graft_glue_iff (d : FiniteForestSeed) (x y : GraftRawPoint (finiteGraftedData d)) :
    (graftedGluePair (finiteGraftedData d) x y ∨ graftedGluePair (finiteGraftedData d) y x) ↔
    forestTreeGlue d x y ∨ forestFoldGlue d x y ∨ forestFoldGlue d y x := by
  constructor
  · rintro (h | h)
    · exact (actual_graft_glue_normal d x y h).imp_right Or.inl
    · rcases actual_graft_glue_normal d y x h with h | h
      · exact Or.inl (forestTreeGlue_symm d y x h)
      · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact forest_tree_glue_actual d x y h
    · exact Or.inl (forest_fold_glue_actual d x y h)
    · exact Or.inr (forest_fold_glue_actual d y x h)

section Diagram
variable (q : MarkedCode) (d : FiniteForestSeed)
  (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
  (r : Vertex (.inl (forgetMark q)) → Fin 3)
  (hLeaf : ∀ v,IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v))
  (hPair : ∀ v w j k,Paired (.inl (forgetMark q)) v j w k ↔
    forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k))

include hPair in
lemma diagram_tree_glue
    (hCentre : ∀ v j,forestCentre d (e v) (turnSide (r v) j)=vertexCentre (.inl (forgetMark q)) v j)
    (x y : RawPoint (.inl (forgetMark q))) :
    forestTreeGlue d (rawEquiv q d e r x) (rawEquiv q d e r y) ↔
      TreeSideGlue (.inl (forgetMark q)) x y := by
  constructor
  · rintro ⟨v',w',j',k',s,hp,hx,hy⟩
    obtain ⟨v,rfl⟩ := e.surjective v'
    obtain ⟨w,rfl⟩ := e.surjective w'
    obtain ⟨j,hj⟩ := (portRotation (r v)).surjective j'
    obtain ⟨k,hk⟩ := (portRotation (r w)).surjective k'
    rw [portRotation_apply] at hj hk
    subst j';subst k'
    rw [hCentre v j,hCentre w k] at hy
    refine ⟨v,w,j,k,s,(hPair v w j k).mpr hp,?_,?_⟩
    · exact (rawEquiv q d e r).injective (hx.trans (raw_side q d e r v j s).symm)
    · exact (rawEquiv q d e r).injective (hy.trans (raw_side q d e r w k _).symm)
  · rintro ⟨v,w,j,k,s,hp,rfl,rfl⟩
    refine ⟨e v,e w,turnSide (r v) j,turnSide (r w) k,s,
      (hPair v w j k).mp hp,raw_side q d e r v j s,?_⟩
    rw [hCentre v j,hCentre w k]
    exact raw_side q d e r w k _

include hLeaf hPair in
lemma raw_leaf (v : Vertex (.inl (forgetMark q))) (hv : IsLeaf (.inl (forgetMark q)) v)
    (z : Triangle) : rawEquiv q d e r (v,z)=(e v,z) := by
  change (e v,rotationEquiv (r v) z)=_
  rw [diagram_leaf_rotation q d e r hLeaf hPair v hv]
  rfl

include hLeaf hPair in
lemma diagram_fold_glue (x y : RawPoint (.inl (forgetMark q))) :
    forestFoldGlue d (rawEquiv q d e r x) (rawEquiv q d e r y) ↔
      FoldSideGlue (.inl (forgetMark q)) x y := by
  constructor
  · rintro ⟨v',s,hv,hx,hy⟩
    obtain ⟨v,rfl⟩ := e.surjective v'
    have hvl := (hLeaf v).mpr hv
    exact ⟨v,s,hvl,
      (rawEquiv q d e r).injective (hx.trans (raw_leaf q d e r hLeaf hPair v hvl _).symm),
      (rawEquiv q d e r).injective (hy.trans (raw_leaf q d e r hLeaf hPair v hvl _).symm)⟩
  · rintro ⟨v,s,hv,rfl,rfl⟩
    exact ⟨e v,s,(hLeaf v).mp hv,raw_leaf q d e r hLeaf hPair v hv _,
      raw_leaf q d e r hLeaf hPair v hv _⟩

end Diagram

lemma actual_diagram_symmetric_glue (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ) (hg : 0<gauge)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hLeaf : ∀ v,IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v))
    (hPair : ∀ v w j k,Paired (.inl (forgetMark q)) v j w k ↔
      forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k))
    (hLambda : ∀ v j,forestLambda d (e v) (turnSide (r v) j)=
      gauge*vertexLambdas (.inl (forgetMark q)) v j)
    (x y : RawPoint (.inl (forgetMark q))) :
    (graftedGluePair (finiteGraftedData d) (rawEquiv q d e r x) (rawEquiv q d e r y) ∨
      graftedGluePair (finiteGraftedData d) (rawEquiv q d e r y) (rawEquiv q d e r x)) ↔
      (GluePair (.inl (forgetMark q)) x y ∨ GluePair (.inl (forgetMark q)) y x) := by
  rw [symmetric_graft_glue_iff d (rawEquiv q d e r x) (rawEquiv q d e r y),
    symmetric_gluePair_iff (.inl (forgetMark q)) x y,
    diagram_tree_glue q d e r hPair (diagram_centres q d e r gauge hg hq hLambda) x y,
    diagram_fold_glue q d e r hLeaf hPair x y,diagram_fold_glue q d e r hLeaf hPair y x]

end WP.V5.Brownian.BC.FiniteForestGeometry
