import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.Orbit

/-! Exposed SAME actual equivalence and proved local gluing data, for physical
cut/decoration consumers. These are conclusions, never new source fields. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootCutGeometry
open Common VertexRoot P0RootProposal RootForestAddresses RootForestEdges RootForestLocalData RootForestGeometry
open WP.V5.Brownian.BC.Geometry

theorem actual_complete_root_diagram (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (m : PatchRootMark d.1) :
    ∃ e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m),
      (∀ z : RootAddressCarrier d,
        (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z) ∧
      (∀ v,IsLeaf (.inr w) v ↔ graftLeaf (rootGraftedData d m) (e v)) ∧
      (∀ v u j k,Paired (.inr w) v j u k ↔ graftPaired (rootGraftedData d m) (e v) j (e u) k) ∧
      (∀ v j,graftCentre (rootGraftedData d m) (e v) j=vertexCentre (.inr w) v j) ∧
      e (sourcePatchVertex w d hd m.1)=Sum.inl m.1 := by
  obtain ⟨e,hAddr,hData⟩ := actual_root_angles_lambdas_centres w d hd m
  refine ⟨e,hAddr,?_,?_,?_,?_⟩
  · intro v
    have h := (hData (e v)).1
    rw [e.symm_apply_apply] at h
    unfold IsLeaf
    rw [h]
    cases e v <;> rfl
  · intro v u j k
    simpa only [e.symm_apply_apply] using actual_root_paired_iff w d hd m e hAddr (e v) (e u) j k
  · intro v j
    have h := (hData (e v)).2.2 j
    rw [e.symm_apply_apply] at h
    cases he : e v <;> simpa only [graftCentre,he,Sum.elim_inl,Sum.elim_inr] using h.symm
  · apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    exact (sourcePatchVertex_address w d hd m.1).trans
      (actual_source_patch_address w d m e hAddr m.1).symm

end WP.V5.Brownian.BC.RootCutGeometry
