import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeActiveCoefficients
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeNumericReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityGridMinimum

/-! Read each physical label directly as a projection of the independent
ordered edge marks. The downward steps use the same mark with opposite sign. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep FiniteLabelledContour WP.V5.Brownian.BC.OrdinaryOffspring

private theorem marks_length (l : List SpatialPlaneContourVisit) :
    (l.filterMap originalPlaneUpIncrement).length = (l.map (fun d => d.visit.step)).count U := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases h : d.visit.step <;> simp [originalPlaneUpIncrement, h, ih]

private theorem mark_at {m : ℕ} (l : List SpatialPlaneContourVisit) (i : Fin l.length)
    (hUp : (l.get i).visit.step = U) (f : Fin m → Fin 3)
    (he : l.filterMap originalPlaneUpIncrement = List.ofFn (fun j => ((f j).val : ℤ) - 1))
    (r : Fin m) (hr : r.val = ((l.take i.val).filterMap originalPlaneUpIncrement).length) :
    (l.get i).targetLabel - (l.get i).sourceLabel = ((f r).val : ℤ) - 1 := by
  let p := (l.take i.val).filterMap originalPlaneUpIncrement
  let x := (l.get i).targetLabel - (l.get i).sourceLabel
  let s := (l.drop (i.val + 1)).filterMap originalPlaneUpIncrement
  have h : p ++ x :: s = List.ofFn (fun j => ((f j).val : ℤ) - 1) := by
    refine Eq.trans ?_ he
    conv_rhs => rw [← List.take_append_drop (i.val + 1) l]
    rw [List.take_succ_eq_append_getElem i.isLt, List.filterMap_append,
      List.filterMap_append, List.append_assoc]
    have hX : originalPlaneUpIncrement l[i.val] = some x := by
      change originalPlaneUpIncrement (l.get i) = some x
      rw [originalPlaneUpIncrement, hUp]
    simp only [List.filterMap_cons, hX, List.filterMap_nil, List.cons_append, List.nil_append]
    rfl
  have hr' : r.val = p.length := hr
  have hu := List.getElem_of_eq h (show r.val < (p ++ x :: s).length by simp [hr'])
  rw [List.getElem_append_right hr'.ge, List.getElem_ofFn] at hu
  have hz : r.val - p.length = 0 := Nat.sub_eq_zero_of_le hr'.le
  simpa only [hz, List.getElem_cons_zero, Fin.eta] using hu

variable {m : ℕ} (hm : 0 < m) (q : PlaneShape m) (f : Fin m → Fin 3)

local notation "F" => DyckWord.toTree (Subtype.val q)
local notation "Rank" => Fin (List.length (planeContour (F)))
local notation "opp" => planeContourOppositePerm (F)
local notation "T" => originalPlaneSpatialTree (q, f)
local notation "E" => originalPlaneSpatialShapeIndex (q, f)
local notation "L" => originalPlaneSpatialContour (T) 0
local notation "C" => originalPlaneLabelledTreeContour hm (q, f)

private def visit (i : Rank) := (L).get ((E).symm i)

private theorem visit_inc (i : Rank) (hi : i < opp i) :
    (visit q f i).targetLabel - (visit q f i).sourceLabel =
      ((f (planeMarkIndex hm q i)).val : ℤ) - 1 := by
  have hu := (planeShape_up_iff q i).mpr hi
  have hh := originalPlaneSpatialShapeIndex_get (q, f) ((E).symm i)
  rw [Equiv.apply_symm_apply] at hh
  rw [hh] at hu
  refine mark_at (L) ((E).symm i) hu f (originalPlaneSpatialContour_mark_readout (q, f)) _ ?_
  rw [marks_length, List.map_take, originalPlaneSpatialContour_shape_readout,
    planeMarkIndex_val hm q i hi]
  rfl

private theorem visit_rev (i : Rank) :
    (visit q f i).targetLabel = (visit q f (opp i)).sourceLabel := by
  have he : (E).symm (opp i) = planeSpatialOpposite (T) 0 ((E).symm i) := by
    apply (E).injective
    rw [originalPlaneSpatialShapeIndex_opposite, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold visit
  rw [he, planeSpatialContour_targetLabel_eq_opposite_sourceLabel]

private def readValue (k : ℕ) : ℝ := (C).contour.label ((C).contour.corner k)

private theorem readValue_zero : readValue hm q f 0 = 0 := by
  let j : PlaneSpatialRank (T) 0 := ⟨0, (C).size_pos⟩
  unfold readValue
  rw [show (C).contour.corner 0 = _ from (C).contour_corner_fin j]
  exact_mod_cast (planeSpatialContour_first_sourceLabel_zero (T) (C).size_pos)

private theorem readValue_diff (i : Rank) :
    readValue hm q f (i.val + 1) - readValue hm q f i.val =
      (((visit q f i).targetLabel - (visit q f i).sourceLabel : ℤ) : ℝ) := by
  let j := (E).symm i
  let k := (C).wrap (j.val + 1)
  have h := (originalPlaneSpatialContour_address_labels (T) 0 _ (List.get_mem (L) j)).2
  have h' := (originalPlaneSpatialContour_address_labels (T) 0 _ (List.get_mem (L) k)).1
  have haddr : ((L).get j).visit.target = ((L).get k).visit.source :=
    planeSpatialContour_cyclic_source (T) 0 j
  rw [haddr, h'] at h
  change readValue hm q f (j.val + 1) - readValue hm q f j.val = _
  unfold readValue
  rw [(C).contour_corner_fin j, Int.cast_sub]
  change (((L).get k).sourceLabel : ℝ) - _ = _
  rw [Option.some.inj h]
  rfl

private theorem readValue_sum (k : ℕ) (hk : k ≤ (planeContour (F)).length) :
    readValue hm q f k = ∑ i ∈ activeReturnEdges opp k,
      ((f (planeMarkIndex hm q i)).val - 1 : ℝ) := by
  induction k with
  | zero => simp [readValue_zero]
  | succ k ih =>
    let i : Rank := ⟨k, hk⟩
    change readValue hm q f (i.val + 1) = ∑ j ∈ activeReturnEdges opp (i.val + 1), _
    have hp := readValue_diff hm q f i
    rw [activeReturnEdges_succ _ (planeContourOppositePerm_involutive (F))]
    specialize ih i.isLt.le
    change readValue hm q f i.val = ∑ j ∈ activeReturnEdges opp i.val, _ at ih
    by_cases hi : i < opp i
    · rw [ite_eq_left hi, Finset.sum_insert (by simp), ← ih]
      rw [visit_inc hm q f i hi, Int.cast_sub, Int.cast_natCast, Int.cast_one] at hp
      exact (sub_eq_iff_eq_add.mp hp)
    · have hlt := lt_of_le_of_ne (le_of_not_gt hi) (planeContourOppositePerm_ne_self (F) i)
      have hi' : opp (opp i) = i := planeContourOppositePerm_involutive (F) i
      have hmem : opp i ∈ activeReturnEdges opp i.val :=
        (mem_activeReturnEdges _ _ _).mpr ⟨hlt, by rw [hi']⟩
      rw [ite_eq_right hi, Finset.sum_erase_eq_sub hmem, ← ih]
      have hv := visit_inc hm q f (opp i) (by rw [hi']; exact hlt)
      rw [visit_rev, hi', ← visit_rev q f i] at hv
      rw [← neg_sub (visit q f i).sourceLabel (visit q f i).targetLabel, hv,
        Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one] at hp
      linarith only [hp]

theorem planeLabelPath_coeffs (hm : 0 < m) (a : ℝ) (q : PlaneShape m) (f : Fin m → Fin 3)
    (k : Fin (2 * m + 1)) :
    planeLabelPath hm a (q, f) (actualMarkedBridgeArityGridTime
      (n := 2 * m) (m := k.val) (Nat.le_of_lt_succ k.isLt)) =
      a * ∑ i, coeffs q k i * ((f i).val - 1 : ℝ) := by
  refine Eq.trans (planeLabelPath_grid hm a (q, f) k.val (Nat.le_of_lt_succ k.isLt)) ?_
  congr 1
  have hk : k.val ≤ (planeContour q.val.toTree).length := by
    rw [planeContour_dyck_duration, q.property]
    exact Nat.le_of_lt_succ k.isLt
  refine (readValue_sum hm q f k.val hk).trans ?_
  rw [← activeMarks_sum hm q k.val (fun i => ((f i).val - 1 : ℝ))]
  simp [coeffs, hm, ite_mul]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
