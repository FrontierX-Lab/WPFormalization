import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalClockConcentration
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalSubtreeExit

/-! The original exit clock inherits concentration from the entry clock
and the exact marked leaf mass of the completed ordinary subtree. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)

/-- The original physical time attained on finishing the returning visit
through a component root address in the original binary tree. -/
def actualOrdinaryPhysicalExitTime (t : FiniteTree) (address : List Bool) : ℝ :=
  ((contourExitIndex (decode t.1 t.2) address : ℝ) + 1) / (finiteContourEdgeVisits t).length

/-- The complete original subtree visit lasts its physical leaf
proportion up to three unit traversals. -/
theorem actualOrdinaryPhysical_subtree_duration_near_leaf_proportion
    (t u : FiniteTree) (address : List Bool)
    (h : treeAfter (decode t.1 t.2) address = some (decode u.1 u.2)) :
    |(actualOrdinaryPhysicalExitTime t address - actualOrdinaryPhysicalEntryTime t address) -
      (u.1.numLeaves : ℝ) / t.1.numLeaves| ≤
      3 / (finiteContourEdgeVisits t).length := by
  let T := decode t.1 t.2
  let U := decode u.1 u.2
  let D := (finiteContourEdgeVisits t).length
  let E := (contourEdgeVisits U).length
  let N := t.1.numLeaves
  let L := u.1.numLeaves
  have hSize (a : FiniteTree) : (decode a.1 a.2).numLeaves = a.1.numLeaves := by
    rw [FirstCut.native_decode_legacy, WP.V5.BC.decode_numLeaves]
  have hIdx := (contourEdgeVisits_exitIndex_spec h).2
  change contourExitIndex T address + 1 = contourEntryIndex T address + E at hIdx
  have hIdx' : (contourExitIndex T address : ℝ) + 1 =
      (contourEntryIndex T address : ℝ) + E := by exact_mod_cast hIdx
  have hDplus := contourEdgeVisits_length_add_two T
  have hD' : (D : ℝ) + 2 = 4 * (N : ℝ) := by
    dsimp only [T, N] at hDplus ⊢
    rw [hSize t] at hDplus
    exact_mod_cast hDplus
  have hEplus := contourEdgeVisits_length_add_two U
  have hE' : (E : ℝ) + 2 = 4 * (L : ℝ) := by
    dsimp only [U, L] at hEplus ⊢
    rw [hSize u] at hEplus
    exact_mod_cast hEplus
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr <| Nat.zero_lt_of_lt <|
    (List.getElem?_eq_some_iff.mp (contourEdgeVisits_exitIndex_spec h).1).1
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (BinaryTree.numLeaves_pos _)
  have hL : (L : ℝ) ≤ N := by
    have hL' := contourLeafPrefixCount_add_subtree_numLeaves_le h
    rw [hSize t, hSize u] at hL'
    exact_mod_cast (show L ≤ N by dsimp [L, N]; omega)
  have hRatio₀ : 0 ≤ (L : ℝ) / N := by positivity
  have hRatio₁ : (L : ℝ) / N ≤ 1 := (div_le_one hN).mpr hL
  have hTime : actualOrdinaryPhysicalExitTime t address - actualOrdinaryPhysicalEntryTime t address =
      ((E : ℝ) - 1) / D := by
    change ((contourExitIndex T address : ℝ) + 1) / D -
      ((contourEntryIndex T address : ℝ) + 1) / D = _
    rw [← sub_div, hIdx']
    ring
  have hEq : ((E : ℝ) - 1) / D - (L : ℝ) / N =
      (-3 + 2 * ((L : ℝ) / N)) / D := by
    field_simp [hD.ne', hN.ne']
    linear_combination N * hE' - L * hD'
  change |(actualOrdinaryPhysicalExitTime t address -
    actualOrdinaryPhysicalEntryTime t address) - (L : ℝ) / N| ≤ 3 / D
  rw [hTime, hEq, abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  exact abs_le.mpr ⟨by linarith only [hRatio₀], by linarith only [hRatio₁]⟩

/-- The uniformly controlled exit sample carries the true marked-subtree
end index, including the terminal index of the whole tree. -/
theorem originalHalfType_fixedLeaf_uniform_physical_exit_clock_vanishes
    (p : ProbabilityMeasure Path) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ChildLaw.conditionedChild n).real
      {t | ∃ (v u : OrdinaryExplorationTree) (i : ℕ) (q : List (List Bool))
        (before after : List (ℕ × ℕ)), v.val.val = t ∧
        (actualOrdinaryPreorderPortPaths v)[i]? = some q ∧
        treeAfter (decode t.1 t.2) q.flatten = some (decode u.val.val.1 u.val.val.2) ∧
        before.length = i ∧ ordinaryMarkedWordReadout t =
          before ++ ordinaryMarkedWordReadout u.val.val ++ after ∧
        ε ≤ |actualOrdinaryPhysicalExitTime t q.flatten -
          ((i + (ordinaryMarkedWordReadout u.val.val).length : ℕ) : ℝ) /
            (ordinaryMarkedWordReadout t).length|})
      atTop (𝓝 0) := by
  let α := ε / 4
  have hα : 0 < α := by dsimp [α]; positivity
  let A (n : ℕ) : Set FiniteTree := {t | ∃ i ≤ (ordinaryMarkedWordReadout t).length,
    α ≤ |(ordinaryMarkedRedPrefix (ordinaryMarkedWordReadout t) i : ℝ) / n -
      (i : ℝ) / (ordinaryMarkedWordReadout t).length|}
  let B : Set FiniteTree := {t | ∃ v : OrdinaryExplorationTree, v.val.val = t ∧
    ∃ (i : ℕ) (_ : i < (ordinaryMarkedWordReadout t).length) (q : List (List Bool)),
      (actualOrdinaryPreorderPortPaths v)[i]? = some q ∧
      α ≤ |actualOrdinaryPhysicalEntryTime t q.flatten -
        (i : ℝ) / (ordinaryMarkedWordReadout t).length|}
  let C : Set FiniteTree :=
    {t | ∃ (v u : OrdinaryExplorationTree) (i : ℕ) (q : List (List Bool))
      (before after : List (ℕ × ℕ)), v.val.val = t ∧
      (actualOrdinaryPreorderPortPaths v)[i]? = some q ∧
      treeAfter (decode t.1 t.2) q.flatten = some (decode u.val.val.1 u.val.val.2) ∧
      before.length = i ∧ ordinaryMarkedWordReadout t =
        before ++ ordinaryMarkedWordReadout u.val.val ++ after ∧
      ε ≤ |actualOrdinaryPhysicalExitTime t q.flatten -
        ((i + (ordinaryMarkedWordReadout u.val.val).length : ℕ) : ℝ) /
          (ordinaryMarkedWordReadout t).length|}
  have hA := originalOrdinaryMarked_redPrefix_ratio_conditioned α hα
  have hB := originalHalfType_fixedLeaf_uniform_physical_entry_clock_vanishes p α hα
  have hSum : Tendsto (fun n : ℕ => (ChildLaw.conditionedChild n).real (A n) +
      (ChildLaw.conditionedChild n).real B) atTop (𝓝 0) := by
    simpa only [add_zero] using hA.add hB
  have hSmall : ∀ᶠ n : ℕ in atTop, 3 / (n : ℝ) < α := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (3 : ℝ)
    have h' : Tendsto (fun n : ℕ => 3 / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using h
    exact h'.eventually (Iio_mem_nhds hα)
  change Tendsto (fun n : ℕ => (ChildLaw.conditionedChild n).real C) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hSum
  filter_upwards [eventually_gt_atTop (0 : ℕ), hSmall] with n hn hSmall
  let ν := ChildLaw.conditionedChild n
  let : IsProbabilityMeasure ν := ChildLaw.conditionedChild_probability n hn
  have hLeaf : ∀ᵐ t ∂ν, t.1.numLeaves = n := by
    unfold ν ChildLaw.conditionedChild
    exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize n)) _
  have hCover : C ≤ᵐ[ν] A n ∪ B := by
    filter_upwards [hLeaf] with t htLeaf ht
    obtain ⟨v, u, i, q, before, after, rfl, hPaths, hRoot, hBefore, hWord, hErr⟩ := ht
    by_contra hOutside
    have hNoA : v.val.val ∉ A n := fun h => hOutside (Or.inl h)
    have hNoB : v.val.val ∉ B := fun h => hOutside (Or.inr h)
    let w := ordinaryMarkedWordReadout v.val.val
    let block := ordinaryMarkedWordReadout u.val.val
    let k := i + block.length
    have hBlock : 0 < block.length := by
      dsimp [block]
      rw [ordinaryMarkedWordReadout_eq_throughRoot, ordinaryMarkedForestWords]
      simp
    have hk : k ≤ w.length := by
      change k ≤ (ordinaryMarkedWordReadout v.val.val).length
      rw [hWord, List.length_append, List.length_append]
      dsimp [k, block]
      omega
    have hi : i < w.length := (Nat.lt_add_of_pos_right hBlock).trans_le hk
    have hEnter : |actualOrdinaryPhysicalEntryTime v.val.val q.flatten -
        (i : ℝ) / w.length| < α := by
      exact lt_of_not_ge fun h => hNoB ⟨v, rfl, i, hi, q, hPaths, h⟩
    have hRed (l : ℕ) (hl : l ≤ w.length) :
        |(ordinaryMarkedRedPrefix w l : ℝ) / n - (l : ℝ) / w.length| < α :=
      lt_of_not_ge fun h => hNoA ⟨l, hl, h⟩
    have hFull := actualOrdinaryPhysical_subtree_duration_near_leaf_proportion
      v.val.val u.val.val q.flatten hRoot
    rw [htLeaf] at hFull
    have hD : n ≤ (finiteContourEdgeVisits v.val.val).length := by
      rw [finiteContourEdgeVisits_length, htLeaf]
      omega
    have hD' : (3 : ℝ) / (finiteContourEdgeVisits v.val.val).length ≤ 3 / (n : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hD)
    have hDuration := hFull.trans_lt (hD'.trans_lt hSmall)
    have hR := ordinaryMarkedRedPrefix_sum_subtree_end v u before after hWord
    rw [hBefore] at hR
    change ordinaryMarkedRedPrefix w k =
      ordinaryMarkedRedPrefix w i + u.val.val.1.numLeaves at hR
    let e (l : ℕ) := (ordinaryMarkedRedPrefix w l : ℝ) / n - (l : ℝ) / w.length
    let f := actualOrdinaryPhysicalEntryTime v.val.val q.flatten - (i : ℝ) / w.length
    let d := (actualOrdinaryPhysicalExitTime v.val.val q.flatten -
      actualOrdinaryPhysicalEntryTime v.val.val q.flatten) - (u.val.val.1.numLeaves : ℝ) / n
    have hEq : actualOrdinaryPhysicalExitTime v.val.val q.flatten - (k : ℝ) / w.length =
        (d + f) + (e k - e i) := by
      dsimp only [d, f, e]
      rw [hR]
      push_cast
      ring
    change ε ≤ |actualOrdinaryPhysicalExitTime v.val.val q.flatten - (k : ℝ) / w.length| at hErr
    rw [hEq] at hErr
    have hMain := abs_add_le (d + f) (e k - e i)
    have hEntry := abs_add_le d f
    have hMarks := abs_sub_le (e k) 0 (e i)
    rw [sub_zero, zero_sub, abs_neg] at hMarks
    have hi' : |e i| < α := hRed i hi.le
    have hk' : |e k| < α := hRed k hk
    change |f| < α at hEnter
    change |d| < α at hDuration
    dsimp only [α] at hEnter hDuration hi' hk'
    linarith only [hErr, hMain, hEntry, hMarks, hEnter, hDuration, hi', hk']
  change ν.real C ≤ ν.real (A n) + ν.real B
  exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hCover)).trans
    (measureReal_union_le _ _)

end WP.V5.Brownian.BC.OrdinaryOffspring
