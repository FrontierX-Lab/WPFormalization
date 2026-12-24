import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSubtreeWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootChildObservation.Relabel
import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedFiniteChild.Partition

/-! The actual retained child's complete DFS interval carries the same
physical visits and root-relative edge labels as its original finite tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Brownian.BC
open Common CyclicReroot RootChildObservation WP.V5.Brownian.BC.Geometry

set_option maxHeartbeats 1000000 in
-- The typed block indexes the actual visits of both decoded trees.
/-- Inside the original subtree interval, height differs by the exact
attaching depth and every edge label by the exact attaching label. -/
theorem actual_finite_subtree_contour_splice (t u : FiniteTree) (p : List Bool)
    (hp : treeAfter (decode t.1 t.2) p = some (decode u.1 u.2)) :
    ∃ (before after : List (List Bool × Bool)) (L : ℝ),
      finiteContourEdgeVisits t =
        before ++ (finiteContourEdgeVisits u).map (fun q => (p ++ q.1,q.2)) ++ after ∧
      trace (.inl t) p = some (.finite (decode u.1 u.2),L) ∧
      before.length + after.length = 4 * (t.1.numLeaves - u.1.numLeaves) ∧
      (∀ (i : Fin (finiteContourEdgeVisits u).length) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
        contourHeightAt (decode t.1 t.2) ((before.length : ℝ) + (i.val : ℝ) + r) =
          (p.length : ℝ) + contourHeightAt (decode u.1 u.2) ((i.val : ℝ) + r)) ∧
      ∀ q : List Bool, (trace (.inl t) (p ++ q)).map Prod.snd =
        ((trace (.inl u) q).map Prod.snd).map (fun label => label + L) := by
  obtain ⟨before,after,hBlock,_⟩ := contourEdgeVisits_subtree_block hp
  have hTrace : projectTraceTree (trace (.inl t) p) = some (decode u.1 u.2) := by
    rw [projectTraceTree_trace,hp]
  obtain ⟨L,hL⟩ : ∃ L : ℝ, trace (.inl t) p = some (.finite (decode u.1 u.2),L) := by
    cases h : trace (.inl t) p with
    | none => simp only [h,projectTraceTree,Option.bind_none,reduceCtorEq] at hTrace
    | some z =>
      obtain ⟨s,L⟩ := z
      cases s with
      | spine i => simp only [h,projectTraceTree,Option.bind_some,finiteStateTree,
          reduceCtorEq] at hTrace
      | finite T =>
        have he : T = decode u.1 u.2 := by
          simpa only [h,projectTraceTree,Option.bind_some,finiteStateTree,Option.some.injEq]
            using hTrace
        subst T
        exact ⟨L,rfl⟩
  have hCount := congrArg List.length hBlock
  change (finiteContourEdgeVisits t).length =
    (before ++ (finiteContourEdgeVisits u).map (fun q => (p ++ q.1,q.2)) ++ after).length at hCount
  simp only [List.length_append,List.length_map,finiteContourEdgeVisits_length] at hCount
  have hPosT := t.1.numLeaves_pos
  have hPosU := u.1.numLeaves_pos
  have hOutside : before.length + after.length = 4 * (t.1.numLeaves - u.1.numLeaves) := by omega
  refine ⟨before,after,L,hBlock,hL,hOutside,?_,?_⟩
  · intro i r hr
    let j : Fin (finiteContourEdgeVisits t).length := ⟨before.length + i.val,by
      have hi := i.isLt
      change before.length + i.val < (contourEdgeVisits (decode t.1 t.2)).length
      rw [hBlock,List.length_append,List.length_append,List.length_map]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (Nat.le_add_right _ _)⟩
    have hMid : (finiteContourEdgeVisits t)[j.val]? =
        some (p ++ ((finiteContourEdgeVisits u).get i).1,
          ((finiteContourEdgeVisits u).get i).2) := by
      change (contourEdgeVisits (decode t.1 t.2))[before.length + i.val]? = _
      rw [hBlock,List.getElem?_append_left (by
        rw [List.length_append,List.length_map]
        exact Nat.add_lt_add_left i.isLt _),
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
        List.getElem?_map,List.getElem?_eq_getElem
          (show i.val < (contourEdgeVisits (decode u.1 u.2)).length from i.isLt)]
      rfl
    have hGet : (finiteContourEdgeVisits t).get j =
        (p ++ ((finiteContourEdgeVisits u).get i).1,((finiteContourEdgeVisits u).get i).2) :=
      Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans hMid)
    have hT := contourHeightAt_step (decode t.1 t.2) j hr
    have hU := contourHeightAt_step (decode u.1 u.2) i hr
    change contourHeightAt (decode t.1 t.2) (((before.length + i.val : ℕ) : ℝ) + r) = _ at hT
    rw [Nat.cast_add] at hT
    change (contourEdgeVisits (decode t.1 t.2)).get j =
      (p ++ ((contourEdgeVisits (decode u.1 u.2)).get i).1,
        ((contourEdgeVisits (decode u.1 u.2)).get i).2) at hGet
    rw [hT,hU,hGet,List.length_append,Nat.cast_add,add_assoc]
  · intro q
    have h := actual_finite_subtree_observation (.inl t) p (decode u.1 u.2) L hL q
    rw [ComponentPruning.pack_decode] at h
    cases ht : trace (.inl t) (p ++ q) <;> cases hu : trace (.inl u) q <;>
      simp_all only [Option.map_none,Option.map_some,reduceCtorEq,Option.some.injEq,Prod.mk.injEq]

namespace SelectedFiniteChild

open FirstCut P0RootProposal NativePortPayload

/-- The original angle-zero selected child occupies its literal contour block
at the first-cut address. Its size subtracts the complete root-forest mass. -/
theorem actual_live_selected_child_contour_splice (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : Common.Followup.actualPrefixCode h q = Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : firstLiteralSpineCut w = (i : ℕ∞)) (hh : i + 2 ≤ h)
    (d : RootInfiniteSeed) (hd : RootRepresents w d) :
    ∃ (p : List Bool) (u : FiniteTree) (before after : List (List Bool × Bool)) (L : ℝ),
      (patchStub d d.2.2.1).val = some p ∧
      u.1.numLeaves = q.1.numLeaves + 1 - finiteRootMass d ∧
      before.length + after.length = 4 * (finiteRootMass d - 1) ∧
      finiteContourEdgeVisits ⟨q.1,q.2.1⟩ =
        before ++ (finiteContourEdgeVisits u).map (fun v => (p ++ v.1,v.2)) ++ after ∧
      (∀ (j : Fin (finiteContourEdgeVisits u).length) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
        contourHeightAt (decode q.1 q.2.1) ((before.length : ℝ) + (j.val : ℝ) + r) =
          (p.length : ℝ) + contourHeightAt (decode u.1 u.2) ((j.val : ℝ) + r)) ∧
      ∀ a : List Bool, (trace (.inl ⟨q.1,q.2.1⟩) (p ++ a)).map Prod.snd =
        ((trace (.inl u) a).map Prod.snd).map (fun label => label + L) := by
  obtain ⟨V,_,hChildren,_,hSize,_⟩ := actual_live_whole_root_leaf_partition h q w hp i hi hh d hd
  obtain ⟨p,hPath,hSub⟩ := hChildren d.2.2.1
  rw [finiteReplacement,dite_eq_left rfl] at hSub
  let u := ComponentPruning.packAngleTree V
  have hDecode : decode u.1 u.2 = V := ComponentPruning.decode_pack V
  have hLeaves : (decode u.1 u.2).numLeaves = u.1.numLeaves := by
    rw [native_decode_legacy,WP.V5.BC.decode_numLeaves]
  rw [hDecode] at hLeaves
  obtain ⟨before,after,L,hBlock,_,hOutside,hHeight,hLabels⟩ :=
    actual_finite_subtree_contour_splice ⟨q.1,q.2.1⟩ u p (hDecode ▸ hSub)
  have hExactSize := hLeaves.symm.trans hSize
  have hMass := u.1.numLeaves_pos
  have hCount : before.length + after.length = 4 * (finiteRootMass d - 1) := by
    rw [hOutside]
    change 4 * (q.1.numLeaves - u.1.numLeaves) = _
    omega
  exact ⟨p,u,before,after,L,hPath,hExactSize,hCount,hBlock,hHeight,hLabels⟩

end SelectedFiniteChild
end WP.V5.Brownian.BC
