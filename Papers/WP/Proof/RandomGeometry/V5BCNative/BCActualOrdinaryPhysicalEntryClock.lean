import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalPreorderHeight

/-! A binary component entry is timed by the physical leaves to its left.
The only corrections are the individual descents along its own address. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common CyclicReroot WP.V5.Brownian.BC.Geometry

/-- Index of the descending visit to an actual binary edge. -/
def contourEntryIndex : AngleTree → List Bool → ℕ
  | .node _ L _, false :: p => 1 + contourEntryIndex L p
  | .node _ L R, true :: p => 1 + (contourEdgeVisits L).length + contourEntryIndex R p
  | _, _ => 0

/-- The number of physical leaves in the left siblings passed along the address. -/
def contourLeafPrefixCount : AngleTree → List Bool → ℕ
  | .node _ L _, false :: p => contourLeafPrefixCount L p
  | .node _ L R, true :: p => L.numLeaves + contourLeafPrefixCount R p
  | _, _ => 0

private theorem treeAfter_nil_cons (b : Bool) (p : List Bool) :
    treeAfter (.nil : AngleTree) (b :: p) = none := by
  simp only [treeAfter,List.foldl_cons,Option.bind_some,treeChild]
  rw [List.foldl_fixed' (fun b => (rfl : (none : Option AngleTree).bind (treeChild b) = none))]

theorem contourEdgeVisits_getElem?_entryIndex (T : AngleTree) (p : List Bool)
    (hp : (treeAfter T p).isSome) :
    (contourEdgeVisits T)[contourEntryIndex T p]? = some (p, true) := by
  induction T generalizing p with
  | nil =>
    cases p with
    | nil => rfl
    | cons b p => simp [treeAfter_nil_cons] at hp
  | node ab L R ihL ihR =>
    cases p with
    | nil => rfl
    | cons b p =>
      cases b
      · have hs := ihL p hp
        obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp hs
        have hb : contourEntryIndex L p <
            ((contourEdgeVisits L).map (fun q => (false :: q.1, q.2))).length := by simpa using hk
        simp only [contourEntryIndex, contourEdgeVisits, List.cons_append, List.nil_append,
          List.append_assoc]
        rw [Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_append_left hb,
          List.getElem?_map, hs]
        rfl
      · have hs := ihR p hp
        obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp hs
        have hb : contourEntryIndex R p <
            ((contourEdgeVisits R).map (fun q => (true :: q.1, q.2))).length := by simpa using hk
        simp only [contourEntryIndex, contourEdgeVisits, List.cons_append, List.nil_append,
          List.append_assoc]
        rw [show 1 + (contourEdgeVisits L).length + contourEntryIndex R p =
          ((contourEdgeVisits L).length + contourEntryIndex R p) + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_append_right (by simp),
          List.length_map, Nat.add_sub_cancel_left, List.getElem?_append_left hb,
          List.getElem?_map, hs]
        rfl

/-- Every right descent adds all visits of a left sibling. Relative to
four times the leaf-prefix count it contributes a correction of minus one. -/
theorem contourEntryIndex_add_two_mul_count_true (T : AngleTree) (p : List Bool)
    (hp : (treeAfter T p).isSome) :
    contourEntryIndex T p + 2 * p.count true =
      4 * contourLeafPrefixCount T p + p.length := by
  induction T generalizing p with
  | nil =>
    cases p with
    | nil => rfl
    | cons b p => simp [treeAfter_nil_cons] at hp
  | node ab L R ihL ihR =>
    cases p with
    | nil => rfl
    | cons b p =>
      cases b
      · have h := ihL p hp
        simp only [contourEntryIndex, contourLeafPrefixCount, List.count_cons,
          show (false == true) = false from rfl, Bool.false_eq_true, ite_false, List.length_cons]
        omega
      · have h := ihR p hp
        have hL := contourEdgeVisits_length_add_two L
        simp only [contourEntryIndex, contourLeafPrefixCount, List.count_cons, beq_self_eq_true,
          ↓reduceIte, List.length_cons]
        omega

theorem contourLeafPrefixCount_lt_numLeaves (T : AngleTree) (p : List Bool)
    (hp : (treeAfter T p).isSome) :
    contourLeafPrefixCount T p < T.numLeaves := by
  induction T generalizing p with
  | nil =>
    cases p with
    | nil => decide
    | cons b p => simp [treeAfter_nil_cons] at hp
  | node ab L R ihL ihR =>
    cases p with
    | nil => exact BinaryTree.numLeaves_pos _
    | cons b p =>
      cases b
      · have h := ihL p hp
        simp only [contourLeafPrefixCount,BinaryTree.numLeaves]
        omega
      · have h := ihR p hp
        simp only [contourLeafPrefixCount,BinaryTree.numLeaves]
        omega

private theorem contourEntry_valid_of_get (T : AngleTree) (p : List Bool)
    (j : Fin (contourEdgeVisits T).length) (hj : (contourEdgeVisits T).get j = (p, true)) :
    (treeAfter T p).isSome := by
  have hmem : (p, true) ∈ contourEdgeVisits T := hj ▸ List.get_mem _ j
  have hfilter : (p, true) ∈ (contourEdgeVisits T).filter (fun q => decide (q.1 = p)) := by
    exact List.mem_filter.mpr ⟨hmem, by simp⟩
  rw [contourEdgeVisits_filter_address] at hfilter
  by_contra hn
  simp [hn] at hfilter

theorem contourEdgeVisits_entryIndex_eq_of_get (T : AngleTree) (p : List Bool)
    (j : Fin (contourEdgeVisits T).length) (hj : (contourEdgeVisits T).get j = (p, true)) :
    j.val = contourEntryIndex T p := by
  have hp := contourEntry_valid_of_get T p j hj
  obtain ⟨hk, hkGet⟩ := List.getElem?_eq_some_iff.mp (contourEdgeVisits_getElem?_entryIndex T p hp)
  exact (contourEdgeVisits_nodup T).eq_of_getElem_eq j.isLt hk (hj.trans hkGet.symm)

/-- The end of the genuine descending visit differs from the physical
leaf proportion by at most the address length plus the endpoint terms. -/
theorem contourEdgeVisits_entry_time_near_leaf_proportion (T : AngleTree) (p : List Bool)
    (j : Fin (contourEdgeVisits T).length) (hj : (contourEdgeVisits T).get j = (p, true)) :
    |((j.val : ℝ) + 1) / (contourEdgeVisits T).length -
      (contourLeafPrefixCount T p : ℝ) / T.numLeaves| ≤
      ((p.length : ℝ) + 3) / (contourEdgeVisits T).length := by
  have hjIdx := contourEdgeVisits_entryIndex_eq_of_get T p j hj
  have hp := contourEntry_valid_of_get T p j hj
  let k := contourLeafPrefixCount T p
  let D := (contourEdgeVisits T).length
  let N := T.numLeaves
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (BinaryTree.numLeaves_pos _)
  have hEq : (j.val : ℝ) + 2 * (p.count true : ℝ) =
      4 * (k : ℝ) + (p.length : ℝ) := by
    exact_mod_cast (hjIdx.symm ▸ contourEntryIndex_add_two_mul_count_true T p hp)
  have hDAdd : (D : ℝ) + 2 = 4 * (N : ℝ) := by
    exact_mod_cast contourEdgeVisits_length_add_two T
  have hCount : (p.count true : ℝ) ≤ (p.length : ℝ) := Nat.cast_le.mpr List.count_le_length
  have hk : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (contourLeafPrefixCount_lt_numLeaves T p hp).le
  have hRatio₀ : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hN.le
  have hRatio₁ : (k : ℝ) / N ≤ 1 := (div_le_one hN).mpr hk
  have hRewrite : ((j.val : ℝ) + 1) / D - (k : ℝ) / N =
      (((j.val : ℝ) + 1 - 4 * k) + 2 * ((k : ℝ) / N)) / D := by
    field_simp [hD.ne',hN.ne']
    linear_combination -(k : ℝ) * hDAdd
  have hLow : -((p.length : ℝ) + 3) ≤
      (j.val : ℝ) + 1 - 4 * k + 2 * ((k : ℝ) / N) := by linarith only [hEq,hCount,hRatio₀]
  have hHigh : (j.val : ℝ) + 1 - 4 * k + 2 * ((k : ℝ) / N) ≤ (p.length : ℝ) + 3 := by
    linarith only [hEq,Nat.cast_nonneg (α := ℝ) (p.count true),hRatio₁]
  change |((j.val : ℝ) + 1) / D - (k : ℝ) / N| ≤ _
  rw [hRewrite,abs_div,abs_of_pos hD]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hLow,hHigh⟩) hD.le

namespace OrdinaryOffspring

/-- At each true ordinary preorder vertex the exact physical entry
time and actual binary height are attained together. The same time is
within an explicit deterministic error of the native physical leaf rank. -/
theorem actualOrdinaryMarkedWordReadout_physical_entry_near_leaf_proportion
    (t : OrdinaryExplorationTree) (i : ℕ) (hi : i < (ordinaryMarkedWordReadout t.val.val).length) :
    ∃ p : List (List Bool), (actualOrdinaryPreorderPortPaths t)[i]? = some p ∧
      p.length = ordinaryArityLadderCount ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) i ∧
      ∃ (j : Fin (finiteContourEdgeVisits t.val.val).length) (s : I),
        (s : ℝ) = ((j.val : ℝ) + 1) / (finiteContourEdgeVisits t.val.val).length ∧
        (finiteContourEdgeVisits t.val.val).get j = (p.flatten, true) ∧
        finiteContourHeightPath t.val.val s = (p.flatten.length : ℝ) + 1 ∧
        |(s : ℝ) -
          (contourLeafPrefixCount (decode t.val.val.1 t.val.val.2) p.flatten : ℝ) /
            t.val.val.1.numLeaves| ≤
          ((p.flatten.length : ℝ) + 3) / (finiteContourEdgeVisits t.val.val).length := by
  obtain ⟨p,hp,hDepth,j,s,hs,hj,hHeight⟩ :=
    actualOrdinaryMarkedWordReadout_physical_entry_height t i hi
  refine ⟨p,hp,hDepth,j,s,hs,hj,hHeight,?_⟩
  have hSize : (decode t.val.val.1 t.val.val.2).numLeaves = t.val.val.1.numLeaves := by
    rw [FirstCut.native_decode_legacy,WP.V5.BC.decode_numLeaves]
  rw [hs,← hSize]
  exact contourEdgeVisits_entry_time_near_leaf_proportion _ p.flatten j hj

end OrdinaryOffspring
end WP.V5.Brownian.BC
