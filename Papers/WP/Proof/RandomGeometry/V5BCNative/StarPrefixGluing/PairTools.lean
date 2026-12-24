import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCarrier.LocalData

/-! Exact four-case adjacency on the already existing graft. No result fields. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace WP.V5.Brownian.BC.StarPrefixGluing
open Common VertexRoot FirstCut HeadBlob RootForestEdges RootForestGeometry StarPrefixCarrier
open WP.V5.Brownian.BC.Geometry

lemma paired_root_root (g : GraftedData) (i l : InteriorIndex g.patch) (j k : Fin 3) :
    graftPaired g (.inl i) j (.inl l) k ↔
      Paired (VertexRoot.patchCode g) (patchVertex g i) j (patchVertex g l) k := by
  constructor
  · rintro (⟨a,b,ha,hb,hp⟩ | ⟨p,a,b,ha,hb,hp⟩ | ⟨p,a,ha,hb,hk,hp⟩ | ⟨p,a,ha,hb,hj,hp⟩)
    · cases Sum.inl.inj ha;cases Sum.inl.inj hb;exact hp
    · cases ha
    · cases hb
    · cases hb
  · exact fun hp => Or.inl ⟨i,l,rfl,rfl,hp⟩

lemma paired_same_child (g : GraftedData) (i : BlackPort g.patch) (c : Code)
    (hc : g.children i=c) (a b : RealChildVertex c) (j k : Fin 3) :
    graftPaired g (childIn g i c hc a) j (childIn g i c hc b) k ↔
      Paired c a.val j b.val k := by
  cases hc
  constructor
  · rintro (⟨x,y,hx,hy,hp⟩ | ⟨p,x,y,hx,hy,hp⟩ | ⟨p,x,hx,hy,hk,hp⟩ | ⟨p,x,hx,hy,hj,hp⟩)
    · cases hx
    · have hi : i=p := congrArg Sigma.fst (Sum.inr.inj hx)
      subst p
      have ha := sigma_mk_injective (β := fun r : BlackPort g.patch => RealChildVertex (g.children r)) (Sum.inr.inj hx)
      have hb := sigma_mk_injective (β := fun r : BlackPort g.patch => RealChildVertex (g.children r)) (Sum.inr.inj hy)
      cases ha;cases hb;exact hp
    · cases hx
    · cases hx
  · exact fun hp => Or.inr (Or.inl ⟨i,a,b,rfl,rfl,hp⟩)

lemma paired_other_child_false (g : GraftedData) (i l : BlackPort g.patch) (hil : i≠l)
    (c e : Code) (hc : g.children i=c) (he : g.children l=e)
    (a : RealChildVertex c) (b : RealChildVertex e) (j k : Fin 3) :
    ¬graftPaired g (childIn g i c hc a) j (childIn g l e he b) k := by
  cases hc;cases he
  rintro (⟨x,y,hx,hy,hp⟩ | ⟨p,x,y,hx,hy,hp⟩ | ⟨p,x,hx,hy,hk,hp⟩ | ⟨p,x,hx,hy,hj,hp⟩)
  · cases hx
  · exact hil ((congrArg Sigma.fst (Sum.inr.inj hx)).trans
      (congrArg Sigma.fst (Sum.inr.inj hy)).symm)
  · cases hx
  · cases hx

lemma paired_root_child (g : GraftedData) (i : InteriorIndex g.patch)
    (p : BlackPort g.patch) (c : Code) (hc : g.children p=c)
    (a : RealChildVertex c) (j k : Fin 3) :
    graftPaired g (.inl i) j (childIn g p c hc a) k ↔
      a.val.val=some [] ∧ k=0 ∧
        Paired (VertexRoot.patchCode g) (patchVertex g i) j (blackStub g p) 0 := by
  cases hc
  constructor
  · rintro (⟨x,y,hx,hy,hp⟩ | ⟨r,x,y,hx,hy,hp⟩ | ⟨r,x,hx,hy,hk,hp⟩ | ⟨r,x,hx,hy,hj,hp⟩)
    · cases hy
    · cases hx
    · have hr : p=r := congrArg Sigma.fst (Sum.inr.inj hy)
      subst r
      have ha := sigma_mk_injective (β := fun r : BlackPort g.patch => RealChildVertex (g.children r)) (Sum.inr.inj hy)
      cases Sum.inl.inj hx
      exact ⟨congrArg (fun v : RealChildVertex (g.children p) => v.val.val) ha,hk,hp⟩
    · cases hx
  · rintro ⟨ha,hk,hp⟩
    have hav : a=firstChildVertex g p := Subtype.ext (Subtype.ext ha)
    exact Or.inr (Or.inr (Or.inl ⟨p,i,rfl,congrArg (childIn g p _ rfl) hav,hk,hp⟩))

lemma paired_symm_iff (g : GraftedData) (v w : GraftVertex g) (j k : Fin 3) :
    graftPaired g v j w k ↔ graftPaired g w k v j :=
  ⟨graftPaired_symm g v w j k,graftPaired_symm g w v k j⟩

end WP.V5.Brownian.BC.StarPrefixGluing
