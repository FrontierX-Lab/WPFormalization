import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestEdges.Paired
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalComplex.GlueRelation

/-! Exact symmetric gluing normal form for the existing full graft carrier.
All artificial incoming child roots and black stubs remain excluded. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace WP.V5.Brownian.BC.RootForestGeometry
open Common VertexRoot RootForestEdges
open WP.V5.Brownian.BC.Geometry CyclicReroot

def graftCentre (g : GraftedData) : GraftVertex g → Fin 3 → ℝ :=
  Sum.elim (fun i => vertexCentre (VertexRoot.patchCode g) (patchVertex g i))
    (fun v => vertexCentre (g.children v.1) v.2.val)

def graftLeaf (g : GraftedData) : GraftVertex g → Prop :=
  Sum.elim (fun i => IsLeaf (VertexRoot.patchCode g) (patchVertex g i))
    (fun v => IsLeaf (g.children v.1) v.2.val)

def graftTreeGlue (g : GraftedData) (x y : GraftRawPoint (g)) : Prop :=
  ∃ (v w : GraftVertex (g)) (j k : Fin 3) (s : ℝ), graftPaired g v j w k ∧
    x=(v,triangleSide j s) ∧ y=(w,triangleSide k (graftCentre g v j+graftCentre g w k-s))

def graftFoldGlue (g : GraftedData) (x y : GraftRawPoint (g)) : Prop :=
  ∃ (v : GraftVertex (g)) (s : ℝ), graftLeaf g v ∧
    x=(v,triangleSide 1 s) ∧ y=(v,triangleSide 2 (-s))

lemma graftPaired_symm (g : GraftedData)
    (v w : GraftVertex (g)) (j k : Fin 3) :
    graftPaired g v j w k → graftPaired g w k v j := by
  rintro (⟨i,l,rfl,rfl,hp⟩ | ⟨p,a,b,rfl,rfl,hp⟩ |
    ⟨p,i,rfl,rfl,hk,hp⟩ | ⟨p,i,rfl,rfl,hj,hp⟩)
  · exact Or.inl ⟨l,i,rfl,rfl,hp.symm⟩
  · exact Or.inr (Or.inl ⟨p,b,a,rfl,rfl,hp.symm⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨p,i,rfl,rfl,hk,hp⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨p,i,rfl,rfl,hj,hp⟩))

lemma graftTreeGlue_symm (g : GraftedData) (x y : GraftRawPoint (g)) :
    graftTreeGlue g x y → graftTreeGlue g y x := by
  rintro ⟨v,w,j,k,s,hp,hx,hy⟩
  refine ⟨w,v,k,j,graftCentre g v j+graftCentre g w k-s,
    graftPaired_symm g v w j k hp,hy,?_⟩
  exact hx.trans (congrArg (fun a : ℝ => (v,triangleSide j a)) (by ring))

lemma graft_tree_glue_actual (g : GraftedData) (x y : GraftRawPoint (g))
    (h : graftTreeGlue g x y) :
    graftedGluePair (g) x y ∨ graftedGluePair (g) y x := by
  obtain ⟨v,w,j,k,s,hp,rfl,rfl⟩ := h
  rcases hp with ⟨i,l,rfl,rfl,hp⟩ | ⟨p,a,b,rfl,rfl,hp⟩ |
    ⟨p,i,rfl,rfl,hk,hp⟩ | ⟨p,i,rfl,rfl,hj,hp⟩
  · have hh := (symmetric_gluePair_iff (patchCode (g)) _ _).mpr
      (Or.inl ⟨patchVertex _ i,patchVertex _ l,j,k,s,hp,rfl,rfl⟩)
    rcases hh with hh | hh
    · exact Or.inl (Or.inl ⟨i,l,_,_,rfl,rfl,hh⟩)
    · exact Or.inr (Or.inl ⟨l,i,_,_,rfl,rfl,hh⟩)
  · have hh := (symmetric_gluePair_iff (g.children p) _ _).mpr
      (Or.inl ⟨a.val,b.val,j,k,s,hp,rfl,rfl⟩)
    rcases hh with hh | hh
    · exact Or.inl (Or.inr (Or.inl ⟨p,a,b,_,_,rfl,rfl,hh⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨p,b,a,_,_,rfl,rfl,hh⟩))
  · subst k
    exact Or.inl (Or.inr (Or.inr ⟨p,i,j,s,hp,rfl,rfl⟩))
  · subst j
    refine Or.inr (Or.inr (Or.inr ⟨p,i,k,graftCentre g (Sum.inr ⟨p,firstChildVertex (g) p⟩) 0+
      graftCentre g (Sum.inl i) k-s,hp,rfl,?_⟩))
    apply Prod.ext
    · rfl
    · apply congrArg (triangleSide 0)
      change s=vertexCentre (patchCode (g)) (patchVertex (g) i) k+
        vertexCentre (g.children p) (firstChildVertex (g) p).val 0-
        (vertexCentre (g.children p) (firstChildVertex (g) p).val 0+
          vertexCentre (patchCode (g)) (patchVertex (g) i) k-s)
      ring

lemma graft_fold_glue_actual (g : GraftedData) (x y : GraftRawPoint (g))
    (h : graftFoldGlue g x y) : graftedGluePair (g) x y := by
  obtain ⟨v,s,hv,rfl,rfl⟩ := h
  cases v with
  | inl i => exact Or.inl ⟨i,i,_,_,rfl,rfl,Or.inr ⟨patchVertex _ i,s,hv,rfl,rfl⟩⟩
  | inr v => exact Or.inr (Or.inl ⟨v.1,v.2,v.2,_,_,rfl,rfl,Or.inr ⟨v.2.val,s,hv,rfl,rfl⟩⟩)

lemma actual_graft_glue_normal (g : GraftedData) (x y : GraftRawPoint (g))
    (h : graftedGluePair (g) x y) :
    graftTreeGlue g x y ∨ graftFoldGlue g x y := by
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
      have hil : i=l := (interiorGeometricVertex g.patch g.angles).injective (hv'.trans hw'.symm)
      subst l
      have hLeaf : graftLeaf g (Sum.inl i) := by
        change IsLeaf (patchCode (g)) (patchVertex (g) i)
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
      have hLeaf : graftLeaf g (Sum.inr ⟨p,a⟩) := by
        change IsLeaf (g.children p) a.val
        exact hv'.symm ▸ hv
      exact Or.inr ⟨Sum.inr ⟨p,a⟩,s,hLeaf,hx.trans (Prod.ext rfl (Prod.mk.inj hz).2),
        hy.trans (Prod.ext rfl (Prod.mk.inj hq).2)⟩
  · exact Or.inl ⟨Sum.inl i,Sum.inr ⟨p,firstChildVertex (g) p⟩,k,0,s,
      Or.inr (Or.inr (Or.inl ⟨p,i,rfl,rfl,rfl,hp⟩)),hx,hy⟩

lemma symmetric_graft_glue_iff (g : GraftedData) (x y : GraftRawPoint (g)) :
    (graftedGluePair (g) x y ∨ graftedGluePair (g) y x) ↔
    graftTreeGlue g x y ∨ graftFoldGlue g x y ∨ graftFoldGlue g y x := by
  constructor
  · rintro (h | h)
    · exact (actual_graft_glue_normal g x y h).imp_right Or.inl
    · rcases actual_graft_glue_normal g y x h with h | h
      · exact Or.inl (graftTreeGlue_symm g y x h)
      · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact graft_tree_glue_actual g x y h
    · exact Or.inl (graft_fold_glue_actual g x y h)
    · exact Or.inr (graft_fold_glue_actual g y x h)


end WP.V5.Brownian.BC.RootForestGeometry
