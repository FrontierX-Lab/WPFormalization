import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftRead
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicInterior.Interior
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutPair

/-! Every substituted black edge is cut in the actual marked trajectory. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open CyclicReroot RootForestAddresses RootForestEdges FirstCut

theorem half_congr {c d : Code} {u : Vertex c} {v : Vertex d}
    (h : vertexAngles c u = vertexAngles d v) (j : Fin 3) :
    NonobtuseHalf c u j ↔ NonobtuseHalf d v j := by
  cases he : vertexAngles d v with
  | none =>
    unfold NonobtuseHalf
    rw [h,he]
  | some ab =>
    exact (actual_NonobtuseHalf_head c u ab (h.trans he) j).trans
      (actual_NonobtuseHalf_head d v ab he j).symm

theorem finite_entry_half {c : Code} (u : Vertex c) (t : FiniteTree)
    (h : vertexAngles c u = nodeAngles c (entry t))
    (ht : StrictAdmissible (Real.pi / 2) t.1 t.2) : NonobtuseHalf c u 0 := by
  rcases t with ⟨s,x⟩
  cases s with
  | nil =>
    change vertexAngles c u = none at h
    unfold NonobtuseHalf
    rw [h]
    trivial
  | node a l r =>
    cases a
    exact (nonobtuse_incoming_iff c u (firstAngles l r x) h
      ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.2.1).mpr ht.2.2.2.2.1.le

theorem boundary_vertex (w : Spine 0) (d : RootInfiniteSeed)
    (hc : WholeRootChildren w d)
    (hf : ∀ j, StrictAdmissible (Real.pi / 2)
      (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (j : BlackPort d.1) :
    ∃ v : Vertex (.inr w), v.val = (patchStub d j).val ∧
      incomingLabel (.inr w) v = incomingLabel (patchCode d) (patchStub d j) ∧
      NonobtuseHalf (.inr w) v 0 := by
  obtain ⟨a,L,ha,hl,h⟩ := hc j
  suffices ∃ q, trace (.inr w) a = some (q,L) ∧
      ∀ v : Vertex (.inr w), vertexAngles (.inr w) v = nodeAngles (.inr w) q →
        NonobtuseHalf (.inr w) v 0 by
    obtain ⟨q,hq,hu⟩ := this
    have hv : ValidAddress (.inr w) a := by simp [ValidAddress,hq]
    refine ⟨addressVertex _ a hv,ha.symm,?_,hu _ ?_⟩
    · change ((trace (.inr w) a).map Prod.snd).getD 0 = _
      rw [hq]
      exact hl
    · change (trace (.inr w) a).bind (fun z => nodeAngles (.inr w) z.1) = _
      rw [hq]
      rfl
  split at h
  next hj =>
    obtain ⟨m,hm,ht⟩ := h
    refine ⟨.spine m,hm,fun v hv => ?_⟩
    have hv' : vertexAngles (.inr w) v = vertexAngles (.inr w) (spineVertex w m) :=
      hv.trans (spineVertex_angles w m).symm
    apply (half_congr hv' _).mpr
    apply (spine_incoming_nonobtuse w m).mpr
    have h0 : Real.pi / 2 < finiteType (d.2.2.2.2.val 0) +
        continuationType (d.2.2.2.2.val 0) := (d.2.2.2.2.property 0).2.2.1
    rw [ht 0] at h0
    exact h0.le
  next hj =>
    obtain ⟨t,ht,hpack⟩ := h
    refine ⟨.finite t,ht,fun v hv => ?_⟩
    have hstrict := hf ⟨j,hj⟩
    rw [← hpack] at hstrict
    apply finite_entry_half v (ComponentPruning.packAngleTree t) _ hstrict
    unfold entry
    rw [ComponentPruning.decode_pack]
    exact hv

theorem assembled_boundary (w : Spine 0) (d : RootInfiniteSeed)
    (hr : RootPortRed d.1) (hx : BlobPatchCell d.1 d.2.1)
    (hu : RootCoordinates w d) (hc : WholeRootChildren w d)
    (hf : ∀ j, StrictAdmissible (Real.pi / 2)
      (d.2.2.2.1 j).1 (d.2.2.2.1 j).2) :
    RootBoundary w d := by
  intro j
  obtain ⟨v,hv,hl,hh⟩ := boundary_vertex w d hc hf j
  refine ⟨v,hv,hl,?_⟩
  intro i a b hp
  obtain ⟨u,ha,hθ,_⟩ := hu i
  have hI : IsInterior d.1 (interiorEmbedding d.1 i) := ⟨i,rfl⟩
  have hB : ¬ IsInterior d.1 (vertexPartitionEquiv d.1.shape (.inr j.val)) :=
    fun h => j.property ((isInterior_leaf_iff d.1 j.val).mp h)
  have he := (hx.2.2 (interiorEmbedding d.1 i) (vertexPartitionEquiv d.1.shape (.inr j.val))
    a b hp).2.1 ⟨hI,hB⟩
  have hp' := (paired_address_congr _ _ u v _ _ ha hv a b).mpr hp
  have hb := (paired_outside_cone (patchCode d) (patchInterior d i) (patchStub d j)
    (rootPortPath d j) [] (by
      rw [List.append_nil]
      obtain ⟨p,hp',hrest⟩ := hc j
      simp only [rootPortPath,hrest.1,Option.getD_some])
    (actual_patch_not_below_port d hr i j) a b hp).2
  exact ⟨u,ha,hp',(half_congr hθ _).mpr he.2.1,hb.symm ▸ hh⟩

end WP.V5.Brownian.BC.P0AuthorRebase
