import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalPatchVisits
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalSubtreeRelocation

/-! All physical directed visits come from one actual retained patch
and have a genuine ordinary entry or exit nearby in the same patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private def boundaryClockChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j, h.1⟩, h.2.1⟩

private theorem nil_mem_preorder_boundary (t : OrdinaryExplorationTree) :
    [] ∈ actualOrdinaryPreorderPortPaths t := by
  rw [actualOrdinaryPreorderPortPaths]
  exact List.mem_cons_self

private theorem cons_mem_preorder_boundary (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) (p : List (List Bool))
    (hp : p ∈ actualOrdinaryPreorderPortPaths (boundaryClockChild t j)) :
    ordinaryRootBlackChildAddress (ordinaryRootReadout t.val.val) j :: p ∈
      actualOrdinaryPreorderPortPaths t := by
  rw [actualOrdinaryPreorderPortPaths]
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨j, mem_ordinaryRootBlackOrder _ j,
    List.mem_map.mpr ⟨p, hp, rfl⟩⟩

/-- Locate every genuine original directed visit in an actual ordinary
patch. Up to the number of traversals in that retained patch, its
endpoint follows either its ordinary component entry or the exit of
one of that component's immediately attached actual black children. -/
theorem actualOrdinaryPreorderPortPaths_physical_visit_near_same_patch_boundary
    (t : OrdinaryExplorationTree) (i : ℕ) (q : List Bool × Bool)
    (hAt : (finiteContourEdgeVisits t.val.val)[i]? = some q) :
    ∃ (u : OrdinaryExplorationTree) (p : List (List Bool)) (v : List Bool × Bool) (b : ℕ),
      p ∈ actualOrdinaryPreorderPortPaths t ∧
      treeAfter (decode t.val.val.1 t.val.val.2) p.flatten =
        some (decode u.val.val.1 u.val.val.2) ∧ q = (p.flatten ++ v.1, v.2) ∧
      let r := ordinaryRootReadout u.val.val
      v ∈ contourEdgeVisits (decode r.1.1 r.2.1) ∧ b ≤ i + 1 ∧
      i + 1 ≤ b + (contourEdgeVisits (decode r.1.1 r.2.1)).length ∧
      (b = contourEntryIndex (decode t.val.val.1 t.val.val.2) p.flatten + 1 ∨
        ∃ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
          p ++ [ordinaryRootBlackChildAddress r j] ∈ actualOrdinaryPreorderPortPaths t ∧
          b = contourExitIndex (decode t.val.val.1 t.val.val.2)
            (p.flatten ++ ordinaryRootBlackChildAddress r j) + 1) := by
  classical
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction generalizing i q with
  | h t ih =>
    let T := decode t.val.val.1 t.val.val.2
    let r := ordinaryRootReadout t.val.val
    by_cases hNone : ∀ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
        ¬ ordinaryRootBlackChildAddress r j <+: q.1
    · obtain ⟨hMem, lo, hLo, hNear, hA⟩ :=
        actual_ordinary_root_patch_visit_near_previous_boundary t.val i q hAt hNone
      rcases hA with rfl | ⟨j, hExit⟩
      · refine ⟨t, [], q, 1, nil_mem_preorder_boundary t, rfl, ?_,
          hMem, by omega, by omega, Or.inl ?_⟩
        · cases q; rfl
        · change 1 = contourEntryIndex T [] + 1
          cases T <;> rfl
      · refine ⟨t, [], q, lo, nil_mem_preorder_boundary t, rfl, ?_,
          hMem, by omega, by omega, Or.inr ⟨j, ?_, hExit⟩⟩
        · cases q; rfl
        · exact cons_mem_preorder_boundary t j [] (nil_mem_preorder_boundary _)
    · push Not at hNone
      obtain ⟨j, hJ⟩ := hNone
      let child := boundaryClockChild t j
      let U := decode child.val.val.1 child.val.val.2
      let a := ordinaryRootBlackChildAddress r j
      have hAddr : treeAfter T a = some U := actual_ordinary_child_at_physical_address t.val j
      obtain ⟨k, w, hI, hLocal, hQ⟩ := contourEdgeVisits_subtree_get_of_prefix hAddr i q hAt hJ
      have hSmall : size.rel child t := (ordinaryRootReadout_child_strict_and_size t j).2.2
      obtain ⟨u, p, v, b, hp, hRoot, hWV, hMem, hB, hNear, hBoundary⟩ := ih child hSmall k w hLocal
      let d := contourEntryIndex T a
      let r' := ordinaryRootReadout u.val.val
      have hI' : i = d + k := hI
      refine ⟨u, a :: p, v, d + b, cons_mem_preorder_boundary t j p hp, ?_,
        ?_, hMem, by omega, ?_, ?_⟩
      · rw [List.flatten_cons, ordinary_physical_treeAfter_append hAddr]
        exact hRoot
      · rw [List.flatten_cons, hQ, hWV, List.append_assoc]
      · change i + 1 ≤ d + b + (contourEdgeVisits (decode r'.1.1 r'.2.1)).length
        change k + 1 ≤ b + (contourEdgeVisits (decode r'.1.1 r'.2.1)).length at hNear
        omega
      · rcases hBoundary with hEntry | ⟨j', hP', hExit⟩
        · apply Or.inl
          have hRootSome : (treeAfter U p.flatten).isSome := by
            have h : treeAfter U p.flatten = some (decode u.val.val.1 u.val.val.2) := hRoot
            rw [h]
            trivial
          rw [List.flatten_cons, contourEntryIndex_append_subtree hAddr hRootSome]
          change d + b = d + contourEntryIndex U p.flatten + 1
          change b = contourEntryIndex U p.flatten + 1 at hEntry
          rw [hEntry, Nat.add_assoc]
        · right
          refine ⟨j', cons_mem_preorder_boundary t j _ hP', ?_⟩
          let a' := ordinaryRootBlackChildAddress r' j'
          have hChildAddr := actual_ordinary_child_at_physical_address u.val j'
          have hNext :
              treeAfter U (p.flatten ++ a') =
                some (decode (r'.2.2 j').1 (r'.2.2 j').2) := by
            rw [ordinary_physical_treeAfter_append hRoot]
            exact hChildAddr
          change d + b = contourExitIndex T ((a ++ p.flatten) ++ a') + 1
          rw [List.append_assoc, contourExitIndex_append_subtree hAddr hNext]
          change b = contourExitIndex U (p.flatten ++ a') + 1 at hExit
          rw [hExit, Nat.add_assoc]

end WP.V5.Brownian.BC.OrdinaryOffspring
