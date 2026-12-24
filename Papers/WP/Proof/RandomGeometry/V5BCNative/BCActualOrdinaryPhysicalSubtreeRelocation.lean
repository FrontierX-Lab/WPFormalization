import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalExitClock

/-! Indices and directed visit tags relocate exactly in the contiguous
visit window of the genuine original subtree. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common CyclicReroot WP.V5.Brownian.BC.Geometry

private theorem contourEdgeVisits_at_root_entry (T : AngleTree) :
    (contourEdgeVisits T)[0]? = some ([], true) := by cases T <;> rfl

/-- The whole real subtree block occurs in the ambient binary contour
with its physical descending rank as the offset. -/
theorem contourEdgeVisits_subtree_block_at_entryIndex {T U : AngleTree} {p : List Bool}
    (hp : treeAfter T p = some U) :
    ∃ before after, before.length = contourEntryIndex T p ∧
      contourEdgeVisits T = before ++
        (contourEdgeVisits U).map (fun q => (p ++ q.1, q.2)) ++ after := by
  obtain ⟨before, after, hBlock, _⟩ := contourEdgeVisits_subtree_block hp
  change contourEdgeVisits T = before ++
    (contourEdgeVisits U).map (fun q => (p ++ q.1, q.2)) ++ after at hBlock
  have h0 : 0 < (contourEdgeVisits U).length :=
    (List.getElem?_eq_some_iff.mp (contourEdgeVisits_at_root_entry U)).1
  have hGet : (contourEdgeVisits T)[before.length]? = some (p, true) := by
    rw [hBlock, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_append_left (by simpa using h0), List.getElem?_map,
      contourEdgeVisits_at_root_entry U]
    simp
  obtain ⟨hi, hiGet⟩ := List.getElem?_eq_some_iff.mp hGet
  exact ⟨before, after, contourEdgeVisits_entryIndex_eq_of_get T p ⟨_, hi⟩ hiGet, hBlock⟩

theorem contourEdgeVisits_subtree_get_offset {T U : AngleTree} {p : List Bool}
    (hp : treeAfter T p = some U) (i : ℕ) (hi : i < (contourEdgeVisits U).length) :
    (contourEdgeVisits T)[contourEntryIndex T p + i]? =
      ((contourEdgeVisits U)[i]?).map (fun q => (p ++ q.1, q.2)) := by
  obtain ⟨before, after, hLen, hBlock⟩ := contourEdgeVisits_subtree_block_at_entryIndex hp
  rw [hBlock, ← hLen, List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hi), List.getElem?_map]

theorem contourEntryIndex_append_subtree {T U : AngleTree} {p q : List Bool}
    (hp : treeAfter T p = some U) (hq : (treeAfter U q).isSome) :
    contourEntryIndex T (p ++ q) = contourEntryIndex T p + contourEntryIndex U q := by
  have hGet := contourEdgeVisits_getElem?_entryIndex U q hq
  have hAt := contourEdgeVisits_subtree_get_offset hp _ (List.getElem?_eq_some_iff.mp hGet).1
  rw [hGet] at hAt
  obtain ⟨hi, hiGet⟩ := List.getElem?_eq_some_iff.mp hAt
  exact (contourEdgeVisits_entryIndex_eq_of_get T (p ++ q) ⟨_, hi⟩ hiGet).symm

theorem contourExitIndex_append_subtree {T U V : AngleTree} {p q : List Bool}
    (hp : treeAfter T p = some U) (hq : treeAfter U q = some V) :
    contourExitIndex T (p ++ q) = contourEntryIndex T p + contourExitIndex U q := by
  have hGet := (contourEdgeVisits_exitIndex_spec hq).1
  have hAt := contourEdgeVisits_subtree_get_offset hp _ (List.getElem?_eq_some_iff.mp hGet).1
  rw [hGet] at hAt
  obtain ⟨hi, hiGet⟩ := List.getElem?_eq_some_iff.mp hAt
  change (contourEdgeVisits T).idxOf (p ++ q, false) =
    contourEntryIndex T p + contourExitIndex U q
  have hId := (contourEdgeVisits_nodup T).idxOf_getElem _ hi
  rw [hiGet] at hId
  exact hId

/-- Every ambient visit whose address descends through the subtree port
is the same local visit translated by the true physical window offset. -/
theorem contourEdgeVisits_subtree_get_of_prefix {T U : AngleTree} {p : List Bool}
    (hp : treeAfter T p = some U) (i : ℕ) (q : List Bool × Bool)
    (hi : (contourEdgeVisits T)[i]? = some q) (hq : p <+: q.1) :
    ∃ (k : ℕ) (w : List Bool × Bool),
      i = contourEntryIndex T p + k ∧
      (contourEdgeVisits U)[k]? = some w ∧ q = (p ++ w.1, w.2) := by
  have hs := (contourEdgeVisits_subtree_indices hp hi).mpr hq
  have hE := (contourEdgeVisits_exitIndex_spec hp).2
  have hA := contourEdgeVisits_getElem?_entryIndex T p (by simp [hp])
  obtain ⟨hk, hkGet⟩ := List.getElem?_eq_some_iff.mp hA
  have hRank : (contourEdgeVisits T).idxOf (p, true) = contourEntryIndex T p := by
    simpa only [hkGet] using (contourEdgeVisits_nodup T).idxOf_getElem _ hk
  rw [hRank, ← contourExitIndex] at hs
  let k := i - contourEntryIndex T p
  have hIndex : i = contourEntryIndex T p + k := by dsimp [k]; omega
  have hk' : k < (contourEdgeVisits U).length := by dsimp [k]; omega
  have hLocal := contourEdgeVisits_subtree_get_offset hp k hk'
  rw [← hIndex, hi] at hLocal
  let w := (contourEdgeVisits U)[k]
  have hw : (contourEdgeVisits U)[k]? = some w := List.getElem?_eq_some_iff.mpr ⟨hk', rfl⟩
  rw [hw, Option.map_some, Option.some.injEq] at hLocal
  exact ⟨k, w, hIndex, hw, hLocal⟩

end WP.V5.Brownian.BC
