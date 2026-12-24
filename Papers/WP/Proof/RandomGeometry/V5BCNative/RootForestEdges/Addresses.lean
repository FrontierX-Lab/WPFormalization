import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestAddresses.Graft

/-! The unfiltered actual root-slot addresses. Injectivity holds for ALL
suffixes, so reverse edge classification cannot hide invalid future paths. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestEdges
open Common VertexRoot P0RootProposal RootForestAddresses
open WP.V5.Brownian.BC.Geometry

abbrev RawSlot (d : RootInfiniteSeed) := InteriorIndex d.1 ⊕ (BlackPort d.1 × List Bool)
def rawSlotAddress (d : RootInfiniteSeed) : RawSlot d → Option (List Bool) :=
  Sum.elim (fun i => (patchInterior d i).val) (fun q => some (rootPortPath d q.1++q.2))

lemma actual_rawSlotAddress_injective (d : RootInfiniteSeed) (hred : RootPortRed d.1) :
    Function.Injective (rawSlotAddress d) := by
  rcases d with ⟨⟨s,red⟩,x,I,f,v⟩
  change red=some (Sum.inl ()) at hred
  subst red
  let D : RootInfiniteSeed := ⟨incomingRedPatch s,(x,⟨I,(f,v)⟩)⟩
  change Function.Injective (rawSlotAddress D)
  have hpath (j : BlackPort (incomingRedPatch s)) : rootPortPath D j=blackPortAddress s j := by
    change (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inr j.val))).val.getD []=_
    rw [←actual_black_port_address s x j]
    rfl
  have he : rawSlotAddress D=actualRootAddressEquiv s := by
    funext z
    cases z with
    | inl i => exact (actual_interior_address s x i).symm
    | inr q =>
      obtain ⟨j,p⟩ := q
      rw [actual_port_cone_address]
      change some (rootPortPath D j++p)=some (blackPortAddress s j++p)
      rw [hpath]
  rw [he]
  exact (actualRootAddressEquiv s).injective

lemma actual_patch_not_below_port (d : RootInfiniteSeed) (hred : RootPortRed d.1)
    (i : InteriorIndex d.1) (j : BlackPort d.1) (p : List Bool) :
    (patchInterior d i).val≠some (rootPortPath d j++p) := by
  intro h
  have he : rawSlotAddress d (Sum.inl i)=rawSlotAddress d (Sum.inr (j,p)) := h
  have hbad := actual_rawSlotAddress_injective d hred he
  cases hbad

lemma actual_child_cone_unique (d : RootInfiniteSeed) (hred : RootPortRed d.1)
    (i j : BlackPort d.1) (p q : List Bool)
    (h : rootPortPath d i++p=rootPortPath d j++q) : i=j ∧ p=q := by
  have he : rawSlotAddress d (Sum.inr (i,p))=rawSlotAddress d (Sum.inr (j,q)) := congrArg some h
  have hp := Sum.inr.inj (actual_rawSlotAddress_injective d hred he)
  exact ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩

lemma actual_source_patch_address (w : Spine 0) (d : RootInfiniteSeed) (m : PatchRootMark d.1)
    (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (i : InteriorIndex d.1) : (e.symm (Sum.inl i)).val=(patchInterior d i).val := hAddr (Sum.inl i)

lemma actual_source_child_address (w : Spine 0) (d : RootInfiniteSeed) (m : PatchRootMark d.1)
    (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (j : BlackPort d.1) (v : RealChildVertex (rootChildrenCode d j)) :
    (e.symm (Sum.inr ⟨j,v⟩)).val=some (rootPortPath d j++v.val.val.getD []) := by
  let p := (actualChildAddressEquiv (rootChildrenCode d j)).symm v
  have he : rootGraftCarrierEquiv d m (Sum.inr ⟨j,p⟩)=Sum.inr ⟨j,v⟩ := by
    exact congrArg (fun u : RealChildVertex (rootChildrenCode d j) =>
      (Sum.inr ⟨j,u⟩ : GraftVertex (rootGraftedData d m)))
        ((actualChildAddressEquiv (rootChildrenCode d j)).apply_symm_apply v)
  have h := hAddr (Sum.inr ⟨j,p⟩)
  rw [he] at h
  exact h

lemma real_child_address (c : Code) (v : RealChildVertex c) : v.val.val=some (v.val.val.getD []) := by
  obtain ⟨⟨p,hp⟩,hn⟩ := v
  cases p with
  | none => exact False.elim (hn rfl)
  | some p => rfl

end WP.V5.Brownian.BC.RootForestEdges
