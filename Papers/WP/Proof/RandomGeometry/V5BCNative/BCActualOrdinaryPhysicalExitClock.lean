import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalLeafPrefix

/-! The genuine end of a returning edge is timed by the physical leaf
prefix which also includes the whole completed subtree. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common CyclicReroot WP.V5.Brownian.BC.Geometry

/-- The returning visit of the genuine original binary address. -/
def contourExitIndex (T : AngleTree) (p : List Bool) : ℕ :=
  (contourEdgeVisits T).idxOf (p, false)

private theorem contourEdgeVisits_root_ends (T : AngleTree) :
    ∃ other : List (List Bool × Bool),
      contourEdgeVisits T = ([], true) :: other ++ [([], false)] := by
  cases T with
  | nil => exact ⟨[], rfl⟩
  | node a L R =>
    exact ⟨(contourEdgeVisits L).map (fun q => (false :: q.1, q.2)) ++
      (contourEdgeVisits R).map (fun q => (true :: q.1, q.2)),
      by simp only [contourEdgeVisits, List.cons_append, List.nil_append, List.append_assoc]⟩

/-- The exact entering and exiting indices enclose all visits of the
original complete subtree at the specified address. -/
theorem contourEdgeVisits_exitIndex_spec {T U : AngleTree} {p : List Bool}
    (hp : treeAfter T p = some U) :
    (contourEdgeVisits T)[contourExitIndex T p]? = some (p, false) ∧
    contourExitIndex T p + 1 = contourEntryIndex T p + (contourEdgeVisits U).length := by
  obtain ⟨before, after, hBlock, _⟩ := contourEdgeVisits_subtree_block hp
  obtain ⟨middle, hU⟩ := contourEdgeVisits_root_ends U
  let M := middle.map fun q : List Bool × Bool => (p ++ q.1, q.2)
  have hV : contourEdgeVisits T = before ++ ((p, true) :: M) ++ (p, false) :: after := by
    rw [hBlock, hU]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    change before ++ ((p ++ [], true) :: M ++ ([(p ++ [], false)] ++ after)) = _
    simp only [List.append_nil, List.singleton_append]
  have hAt : (contourEdgeVisits T)[before.length]? = some (p, true) := by
    rw [hV, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨hi, hiGet⟩ := List.getElem?_eq_some_iff.mp hAt
  have hEntry : before.length = contourEntryIndex T p :=
    contourEdgeVisits_entryIndex_eq_of_get T p ⟨_, hi⟩ hiGet
  let head := before ++ ((p, true) :: M)
  have hRet : (contourEdgeVisits T)[head.length]? = some (p, false) := by
    rw [show contourEdgeVisits T = head ++ (p, false) :: after from hV]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨hk, hkGet⟩ := List.getElem?_eq_some_iff.mp hRet
  have hExit : contourExitIndex T p = head.length := by
    unfold contourExitIndex
    simpa only [hkGet] using (contourEdgeVisits_nodup T).idxOf_getElem head.length hk
  refine ⟨hExit.symm ▸ hRet, ?_⟩
  rw [hExit, ← hEntry]
  change (before ++ (p, true) :: M).length + 1 = before.length + (contourEdgeVisits U).length
  rw [hU]
  simp only [List.length_append, List.length_cons, List.length_nil, M, List.length_map]
  omega

theorem contourLeafPrefixCount_add_subtree_numLeaves_le {T U : AngleTree} {p : List Bool}
    (hp : treeAfter T p = some U) :
    contourLeafPrefixCount T p + U.numLeaves ≤ T.numLeaves := by
  induction T generalizing p with
  | nil =>
    cases p with
    | nil => cases hp; decide
    | cons b p =>
      have hNone : treeAfter (.nil : AngleTree) (b :: p) = none := by
        simp only [treeAfter, List.foldl_cons, Option.bind_some, treeChild]
        rw [List.foldl_fixed'
          (fun b => (rfl : (none : Option AngleTree).bind (treeChild b) = none))]
      rw [hNone] at hp
      contradiction
  | node ab L R ihL ihR =>
    cases p with
    | nil =>
      cases hp
      simp only [contourLeafPrefixCount, Nat.zero_add, le_refl]
    | cons b p =>
      cases b
      · have h := ihL hp
        simp only [contourLeafPrefixCount, BinaryTree.numLeaves]
        omega
      · have h := ihR hp
        simp only [contourLeafPrefixCount, BinaryTree.numLeaves]
        omega

/-- The returning clock includes the leaf mass of the completed subtree.
Only the two end traversals and the original address length contribute
to the normalized time error. -/
theorem contourExitIndex_time_near_completed_leaf_proportion {T U : AngleTree} {p : List Bool}
    (hp : treeAfter T p = some U) :
    |((contourExitIndex T p : ℝ) + 1) / (contourEdgeVisits T).length -
      ((contourLeafPrefixCount T p + U.numLeaves : ℕ) : ℝ) / T.numLeaves| ≤
      ((p.length : ℝ) + 2) / (contourEdgeVisits T).length := by
  have hKeep := contourEdgeVisits_exitIndex_spec hp
  have hIdx := contourEntryIndex_add_two_mul_count_true T p (by simp [hp])
  have hSub := contourEdgeVisits_length_add_two U
  let k := contourLeafPrefixCount T p + U.numLeaves
  let D := (contourEdgeVisits T).length
  let N := T.numLeaves
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr
    (Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp hKeep.1).1)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (BinaryTree.numLeaves_pos _)
  have hEq : contourExitIndex T p + 1 + 2 * p.count true + 2 = 4 * k + p.length := by
    dsimp [k]
    omega
  have hEq' : (contourExitIndex T p : ℝ) + 1 + 2 * (p.count true : ℝ) + 2 =
      4 * (k : ℝ) + (p.length : ℝ) := by exact_mod_cast hEq
  have hDAdd : (D : ℝ) + 2 = 4 * (N : ℝ) := by exact_mod_cast contourEdgeVisits_length_add_two T
  have hCount : (p.count true : ℝ) ≤ (p.length : ℝ) := Nat.cast_le.mpr List.count_le_length
  have hk : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr
    (contourLeafPrefixCount_add_subtree_numLeaves_le hp)
  have hRatio₀ : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hN.le
  have hRatio₁ : (k : ℝ) / N ≤ 1 := (div_le_one hN).mpr hk
  have hRewrite : ((contourExitIndex T p : ℝ) + 1) / D - (k : ℝ) / N =
      (((contourExitIndex T p : ℝ) + 1 - 4 * k) + 2 * ((k : ℝ) / N)) / D := by
    field_simp [hD.ne', hN.ne']
    linear_combination -(k : ℝ) * hDAdd
  have hErr : |(contourExitIndex T p : ℝ) + 1 - 4 * k + 2 * ((k : ℝ) / N)| ≤
      (p.length : ℝ) + 2 := by
    apply abs_le.mpr
    constructor
    · linarith only [hEq', hCount, hRatio₀]
    · linarith only [hEq', Nat.cast_nonneg (α := ℝ) (p.count true), hRatio₁]
  change |((contourExitIndex T p : ℝ) + 1) / D - (k : ℝ) / N| ≤ _
  rw [hRewrite, abs_div, abs_of_pos hD]
  exact div_le_div_of_nonneg_right hErr hD.le

/-- The actual end of the returning visit attains the physical height
of the parent, or zero at the end of the full contour. -/
theorem actualPhysicalHeight_at_subtree_exit (t : FiniteTree) {U : AngleTree} {p : List Bool}
    (hp : treeAfter (decode t.1 t.2) p = some U) :
    ∃ (j : Fin (finiteContourEdgeVisits t).length) (s : I),
      j.val = contourExitIndex (decode t.1 t.2) p ∧
      (s : ℝ) = ((j.val : ℝ) + 1) / (finiteContourEdgeVisits t).length ∧
      (finiteContourEdgeVisits t).get j = (p, false) ∧
      finiteContourHeightPath t s = (p.length : ℝ) := by
  let T := decode t.1 t.2
  obtain ⟨hj, hGet⟩ := List.getElem?_eq_some_iff.mp (contourEdgeVisits_exitIndex_spec hp).1
  let j : Fin (finiteContourEdgeVisits t).length := ⟨_, hj⟩
  let D := (finiteContourEdgeVisits t).length
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  let s : I := ⟨((j.val : ℝ) + 1) / D, by
    refine ⟨by positivity, (div_le_one hD).mpr ?_⟩
    exact_mod_cast Nat.succ_le_of_lt j.isLt⟩
  refine ⟨j, s, rfl, rfl, hGet, ?_⟩
  have hHeight := contourHeightAt_step T j (θ := 1) ⟨zero_le_one, le_rfl⟩
  change contourHeightAt T ((j.val : ℝ) + 1) =
    (((contourEdgeVisits T).get j).1.length : ℝ) +
      if ((contourEdgeVisits T).get j).2 then 1 else 1 - 1 at hHeight
  change (contourEdgeVisits T).get j = (p, false) at hGet
  rw [hGet] at hHeight
  change contourHeightAt T ((D : ℝ) * (((j.val : ℝ) + 1) / D)) = _
  rw [mul_comm, div_mul_cancel₀ _ hD.ne']
  simpa only [Bool.false_eq_true, ite_false, sub_self, add_zero] using hHeight

end WP.V5.Brownian.BC
