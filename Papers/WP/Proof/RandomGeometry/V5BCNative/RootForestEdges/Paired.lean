import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestEdges.Mixed

/-! Whole literal graft adjacency, including both attachment directions.
No geometric or probabilistic correspondence is a premise. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace WP.V5.Brownian.BC.RootForestEdges
open Common VertexRoot P0RootProposal RootForestAddresses
open WP.V5.Brownian.BC.Geometry

def graftPaired (g : GraftedData) (v : GraftVertex g) (j : Fin 3)
    (w : GraftVertex g) (k : Fin 3) : Prop :=
  (∃ (i l : InteriorIndex g.patch),v=Sum.inl i ∧ w=Sum.inl l ∧
    Paired (VertexRoot.patchCode g) (patchVertex g i) j (patchVertex g l) k) ∨
  (∃ (p : BlackPort g.patch) (a b : RealChildVertex (g.children p)),
    v=Sum.inr ⟨p,a⟩ ∧ w=Sum.inr ⟨p,b⟩ ∧ Paired (g.children p) a.val j b.val k) ∨
  (∃ (p : BlackPort g.patch) (i : InteriorIndex g.patch),
    v=Sum.inl i ∧ w=Sum.inr ⟨p,firstChildVertex g p⟩ ∧ k=0 ∧
    Paired (VertexRoot.patchCode g) (patchVertex g i) j (blackStub g p) 0) ∨
  (∃ (p : BlackPort g.patch) (i : InteriorIndex g.patch),
    w=Sum.inl i ∧ v=Sum.inr ⟨p,firstChildVertex g p⟩ ∧ j=0 ∧
    Paired (VertexRoot.patchCode g) (patchVertex g i) k (blackStub g p) 0)

lemma actual_source_first_address (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (j : BlackPort d.1) :
    (e.symm (Sum.inr ⟨j,firstChildVertex (rootGraftedData d m) j⟩)).val=(patchStub d j).val := by
  have h := actual_source_child_address w d m e hAddr j (firstChildVertex (rootGraftedData d m) j)
  change (e.symm (Sum.inr ⟨j,firstChildVertex (rootGraftedData d m) j⟩)).val=some (rootPortPath d j++[]) at h
  simpa only [List.append_nil,actual_rootPortPath_some w d hd j] using h

lemma actual_mixed_paired (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (i : InteriorIndex d.1) (p : BlackPort d.1)
    (v : RealChildVertex (rootChildrenCode d p)) (j k : Fin 3) :
    Paired (.inr w) (e.symm (Sum.inl i)) j (e.symm (Sum.inr ⟨p,v⟩)) k ↔
      v=firstChildVertex (rootGraftedData d m) p ∧ k=0 ∧
      Paired (P0RootProposal.patchCode d) (patchInterior d i) j (patchStub d p) 0 := by
  constructor
  · intro hp
    obtain ⟨hv,hk⟩ := actual_mixed_ports w d hd m e hAddr i p v j k hp
    refine ⟨hv,hk,?_⟩
    subst v
    subst k
    exact (paired_address_congr _ _ _ _ _ _ (actual_source_patch_address w d m e hAddr i)
      (actual_source_first_address w d hd m e hAddr p) j 0).mp hp
  · rintro ⟨rfl,rfl,hp⟩
    exact (paired_address_congr _ _ _ _ _ _ (actual_source_patch_address w d m e hAddr i)
      (actual_source_first_address w d hd m e hAddr p) j 0).mpr hp

lemma actual_children_same_port (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (i l : BlackPort d.1) (a : RealChildVertex (rootChildrenCode d i))
    (b : RealChildVertex (rootChildrenCode d l)) (j k : Fin 3)
    (hp : Paired (.inr w) (e.symm (Sum.inr ⟨i,a⟩)) j (e.symm (Sum.inr ⟨l,b⟩)) k) : i=l := by
  have ha := actual_source_child_address w d m e hAddr i a
  have hb := actual_source_child_address w d m e hAddr l b
  rcases hp with hp | hp
  · obtain ⟨_,t,he,_⟩ := (adjacent_real_iff _ _ _ _ _ ha hb j k).mp hp
    have he' : rootPortPath d i++(a.val.val.getD []++[t])=rootPortPath d l++b.val.val.getD [] := by
      simpa only [List.append_assoc] using he.symm
    exact (actual_child_cone_unique d hd.1 i l _ _ he').1
  · obtain ⟨_,t,he,_⟩ := (adjacent_real_iff _ _ _ _ _ hb ha k j).mp hp
    have he' : rootPortPath d l++(b.val.val.getD []++[t])=rootPortPath d i++a.val.val.getD [] := by
      simpa only [List.append_assoc] using he.symm
    exact (actual_child_cone_unique d hd.1 l i _ _ he').1.symm

lemma actual_same_child_paired (w : Spine 0) (d : RootInfiniteSeed) (m : PatchRootMark d.1)
    (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (p : BlackPort d.1) (a b : RealChildVertex (rootChildrenCode d p)) (j k : Fin 3) :
    Paired (.inr w) (e.symm (Sum.inr ⟨p,a⟩)) j (e.symm (Sum.inr ⟨p,b⟩)) k ↔
      Paired (rootChildrenCode d p) a.val j b.val k := by
  exact paired_real_prepend _ _ _ _ _ _ (rootPortPath d p) _ _
    (actual_source_child_address w d m e hAddr p a) (actual_source_child_address w d m e hAddr p b)
    (real_child_address _ a) (real_child_address _ b) j k

lemma actual_paired_to_graft (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (v u : GraftVertex (rootGraftedData d m)) (j k : Fin 3)
    (hp : Paired (.inr w) (e.symm v) j (e.symm u) k) :
    graftPaired (rootGraftedData d m) v j u k := by
  cases v with
  | inl i =>
    cases u with
    | inl l =>
      exact Or.inl ⟨i,l,rfl,rfl,(paired_address_congr _ _ _ _ _ _
        (actual_source_patch_address w d m e hAddr i) (actual_source_patch_address w d m e hAddr l) j k).mp hp⟩
    | inr q =>
      obtain ⟨p,a⟩ := q
      obtain ⟨ha,hk,hp⟩ := (actual_mixed_paired w d hd m e hAddr i p a j k).mp hp
      exact Or.inr (Or.inr (Or.inl ⟨p,i,rfl,congrArg (fun z : RealChildVertex (rootChildrenCode d p) => (Sum.inr ⟨p,z⟩ : GraftVertex (rootGraftedData d m))) ha,hk,hp⟩))
  | inr q =>
    obtain ⟨p,a⟩ := q
    cases u with
    | inl i =>
      obtain ⟨ha,hj,hp⟩ := (actual_mixed_paired w d hd m e hAddr i p a k j).mp hp.symm
      exact Or.inr (Or.inr (Or.inr ⟨p,i,rfl,congrArg (fun z : RealChildVertex (rootChildrenCode d p) => (Sum.inr ⟨p,z⟩ : GraftVertex (rootGraftedData d m))) ha,hj,hp⟩))
    | inr r =>
      obtain ⟨q,b⟩ := r
      have he := actual_children_same_port w d hd m e hAddr p q a b j k hp
      subst q
      exact Or.inr (Or.inl ⟨p,a,b,rfl,rfl,(actual_same_child_paired w d m e hAddr p a b j k).mp hp⟩)

lemma actual_graft_to_paired (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (v u : GraftVertex (rootGraftedData d m)) (j k : Fin 3)
    (hp : graftPaired (rootGraftedData d m) v j u k) :
    Paired (.inr w) (e.symm v) j (e.symm u) k := by
  rcases hp with ⟨i,l,rfl,rfl,hp⟩ | ⟨p,a,b,rfl,rfl,hp⟩ |
    ⟨p,i,rfl,rfl,hk,hp⟩ | ⟨p,i,rfl,rfl,hj,hp⟩
  · exact (paired_address_congr _ _ _ _ _ _ (actual_source_patch_address w d m e hAddr i)
      (actual_source_patch_address w d m e hAddr l) j k).mpr hp
  · exact (actual_same_child_paired w d m e hAddr p a b j k).mpr hp
  · exact (actual_mixed_paired w d hd m e hAddr i p _ j k).mpr ⟨rfl,hk,hp⟩
  · exact ((actual_mixed_paired w d hd m e hAddr i p _ k j).mpr ⟨rfl,hj,hp⟩).symm

theorem actual_root_paired_iff (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (v u : GraftVertex (rootGraftedData d m)) (j k : Fin 3) :
    Paired (.inr w) (e.symm v) j (e.symm u) k ↔ graftPaired (rootGraftedData d m) v j u k :=
  ⟨actual_paired_to_graft w d hd m e hAddr v u j k,actual_graft_to_paired w d hd m e hAddr v u j k⟩

end WP.V5.Brownian.BC.RootForestEdges
