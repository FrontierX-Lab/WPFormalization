import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalVisitBoundary

/-! All original contour values can be compared at the exact entry or
exit sample within the same actual retained ordinary patch. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private theorem contourEntryIndex_ge_address_length (T : AngleTree) (p : List Bool)
    (h : (treeAfter T p).isSome) : p.length ≤ contourEntryIndex T p := by
  induction T generalizing p with
  | nil =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons b p =>
      have hn : treeAfter (.nil : AngleTree) (b :: p) = none := by
        simp only [treeAfter, List.foldl_cons, Option.bind_some, treeChild]
        rw [List.foldl_fixed'
          (fun b => (rfl : (none : Option AngleTree).bind (treeChild b) = none))]
      simp [hn] at h
  | node x L R ihL ihR =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons b p =>
      cases b
      · have hL := ihL p h
        simp only [contourEntryIndex, List.length_cons]
        omega
      · have hR := ihR p h
        simp only [contourEntryIndex, List.length_cons]
        omega

theorem contourEdgeVisits_mem_address_length_add_one_le (T : AngleTree)
    (q : List Bool × Bool) (h : q ∈ contourEdgeVisits T) :
    q.1.length + 1 ≤ (contourEdgeVisits T).length := by
  have hMem : q ∈ (contourEdgeVisits T).filter (fun r => decide (r.1 = q.1)) :=
    List.mem_filter.mpr ⟨h, by simp⟩
  rw [contourEdgeVisits_filter_address] at hMem
  have hp : (treeAfter T q.1).isSome := by
    by_contra hn
    simp [hn] at hMem
  have hi := List.getElem?_eq_some_iff.mp (contourEdgeVisits_getElem?_entryIndex T q.1 hp)
  exact Nat.succ_le_of_lt ((contourEntryIndex_ge_address_length T q.1 hp).trans_lt hi.1)

theorem contourHeightAt_entryIndex_endpoint (T : AngleTree) (p : List Bool)
    (h : (treeAfter T p).isSome) :
    contourHeightAt T ((contourEntryIndex T p : ℝ) + 1) = (p.length : ℝ) + 1 := by
  obtain ⟨hi, hGet⟩ := List.getElem?_eq_some_iff.mp (contourEdgeVisits_getElem?_entryIndex T p h)
  let j : Fin (contourEdgeVisits T).length := ⟨_, hi⟩
  have hHeight := contourHeightAt_step T j (θ := 1) ⟨zero_le_one, le_rfl⟩
  change (contourEdgeVisits T).get j = (p, true) at hGet
  dsimp only at hHeight
  rw [hGet] at hHeight
  exact hHeight

theorem contourHeightAt_exitIndex_endpoint {T U : AngleTree} {p : List Bool}
    (h : treeAfter T p = some U) :
    contourHeightAt T ((contourExitIndex T p : ℝ) + 1) = (p.length : ℝ) := by
  obtain ⟨hi, hGet⟩ := List.getElem?_eq_some_iff.mp (contourEdgeVisits_exitIndex_spec h).1
  let j : Fin (contourEdgeVisits T).length := ⟨_, hi⟩
  have hHeight := contourHeightAt_step T j (θ := 1) ⟨zero_le_one, le_rfl⟩
  change (contourEdgeVisits T).get j = (p, false) at hGet
  dsimp only at hHeight
  rw [hGet] at hHeight
  simpa only [Bool.false_eq_true, ite_false, sub_self, add_zero] using hHeight

namespace OrdinaryOffspring

private theorem ordinary_root_black_child_address_length_bound (r : OrdinaryRootForest)
    (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :
    (ordinaryRootBlackChildAddress r j).length + 1 ≤
      (contourEdgeVisits (decode r.1.1 r.2.1)).length := by
  let t : FiniteTree := ⟨r.1.1, r.2.1⟩
  let a := ordinaryRootBlackChildAddress r j
  have hAddr : ValidAddress (.inl t) a :=
    (vertexIndexEquiv t (.inr (embedLeafNode r.1.1 j.val))).property
  have hMem : (a, true) ∈ (finiteContourEdgeVisits t).filter (fun q => decide (q.1 = a)) := by
    rw [finiteContourEdgeVisits_filter_actual_edge, ite_eq_left hAddr]
    exact List.mem_cons_self
  exact contourEdgeVisits_mem_address_length_add_one_le _ _ (List.mem_of_mem_filter hMem)

/-- The actual directed visit, at any fractional edge position, is
within the patch's original contour length in both time units and
height units of its genuine ordinary entry or exit sample. -/
theorem actualOrdinaryPhysicalVisit_near_same_patch_boundary_height
    (t : OrdinaryExplorationTree) (i : Fin (finiteContourEdgeVisits t.val.val).length)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let T := decode t.val.val.1 t.val.val.2
    ∃ (u : OrdinaryExplorationTree) (p : List (List Bool)) (b : ℕ),
      p ∈ actualOrdinaryPreorderPortPaths t ∧
      treeAfter T p.flatten = some (decode u.val.val.1 u.val.val.2) ∧
      let r := ordinaryRootReadout u.val.val
      let W := (contourEdgeVisits (decode r.1.1 r.2.1)).length
      |(i.val : ℝ) + θ - (b : ℝ)| ≤ (W : ℝ) ∧
      |contourHeightAt T ((i.val : ℝ) + θ) - contourHeightAt T (b : ℝ)| ≤ (W : ℝ) ∧
      (b = contourEntryIndex T p.flatten + 1 ∨ ∃ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
        p ++ [ordinaryRootBlackChildAddress r j] ∈ actualOrdinaryPreorderPortPaths t ∧
        b = contourExitIndex T (p.flatten ++ ordinaryRootBlackChildAddress r j) + 1) := by
  intro T
  let q := (finiteContourEdgeVisits t.val.val).get i
  have hGet : (finiteContourEdgeVisits t.val.val)[i.val]? = some q :=
    List.getElem?_eq_some_iff.mpr ⟨i.isLt, rfl⟩
  obtain ⟨u, p, v, b, hp, hRoot, hQ, hVisit, hLo, hHi, hBound⟩ :=
    actualOrdinaryPreorderPortPaths_physical_visit_near_same_patch_boundary t i.val q hGet
  let r := ordinaryRootReadout u.val.val
  let W := (contourEdgeVisits (decode r.1.1 r.2.1)).length
  have hDepth : v.1.length + 1 ≤ W := contourEdgeVisits_mem_address_length_add_one_le _ _ hVisit
  have hDepth' : (v.1.length : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast hDepth
  have hW : (1 : ℝ) ≤ W := by linarith only [hDepth', Nat.cast_nonneg (α := ℝ) v.1.length]
  refine ⟨u, p, b, hp, hRoot, ?_, ?_, hBound⟩
  · have hLo' : (b : ℝ) ≤ (i.val : ℝ) + 1 := by exact_mod_cast hLo
    have hHi' : (i.val : ℝ) + 1 ≤ (b : ℝ) + W := by exact_mod_cast hHi
    exact abs_le.mpr ⟨by linarith only [hLo', hθ.1, hW], by linarith only [hHi', hθ.2]⟩
  · have hθ' : (if v.2 then θ else 1 - θ) ∈ Icc (0 : ℝ) 1 := by
      cases v.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true, mem_Icc]
      · exact ⟨by linarith only [hθ.2], by linarith only [hθ.1]⟩
      · exact hθ
    have hH := contourHeightAt_step T i hθ
    dsimp only at hH
    change contourHeightAt T ((i.val : ℝ) + θ) = (q.1.length : ℝ) +
      if q.2 then θ else 1 - θ at hH
    rw [hQ, List.length_append, Nat.cast_add] at hH
    have hLow : (p.flatten.length : ℝ) ≤ contourHeightAt T ((i.val : ℝ) + θ) := by
      rw [hH]
      linarith only [Nat.cast_nonneg (α := ℝ) v.1.length, hθ'.1]
    have hHigh : contourHeightAt T ((i.val : ℝ) + θ) ≤ (p.flatten.length : ℝ) + W := by
      rw [hH]
      linarith only [hθ'.2, hDepth']
    have hAtBoundary : (p.flatten.length : ℝ) ≤ contourHeightAt T (b : ℝ) ∧
        contourHeightAt T (b : ℝ) ≤ (p.flatten.length : ℝ) + W := by
      rcases hBound with hEntry | ⟨j, _, hExit⟩
      · have hP : (treeAfter T p.flatten).isSome := by
          have h : treeAfter T p.flatten = some (decode u.val.val.1 u.val.val.2) := hRoot
          rw [h]
          trivial
        rw [hEntry, Nat.cast_add, Nat.cast_one, contourHeightAt_entryIndex_endpoint T _ hP]
        exact ⟨by linarith, by linarith only [hW]⟩
      · let a := ordinaryRootBlackChildAddress r j
        have hJ : treeAfter T (p.flatten ++ a) = some (decode (r.2.2 j).1 (r.2.2 j).2) := by
          rw [ordinary_physical_treeAfter_append hRoot]
          exact actual_ordinary_child_at_physical_address u.val j
        have hA : (a.length : ℝ) + 1 ≤ W := by
          exact_mod_cast ordinary_root_black_child_address_length_bound r j
        rw [hExit, Nat.cast_add, Nat.cast_one, contourHeightAt_exitIndex_endpoint hJ,
          List.length_append, Nat.cast_add]
        exact ⟨by linarith only [Nat.cast_nonneg (α := ℝ) a.length],
          by linarith only [hA]⟩
    exact abs_le.mpr ⟨by linarith only [hLow, hAtBoundary.2],
      by linarith only [hHigh, hAtBoundary.1]⟩

end OrdinaryOffspring
end WP.V5.Brownian.BC
