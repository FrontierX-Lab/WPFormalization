import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalVisitBoundaryHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPatchVisitCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalExitConcentration

/-! A genuine ordinary grid endpoint approximates each actual physical
binary visit endpoint in both normalized time and normalized height. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

/-- The exact tree-dependent conversion from the normalized arity path
to the normalized physical height path. -/
def originalOrdinaryVisitScaledArityPath (t : FiniteTree) : C(I, ℝ) :=
  let c := actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean
  let m := (ordinaryMarkedWordReadout t).length
  (c * (Real.sqrt (m : ℝ) / Real.sqrt ((t.1.numLeaves : ℝ) + 1))) •
    originalOrdinaryTreeArityPath t

private theorem ordinaryPreorder_position (t : OrdinaryExplorationTree) (q : List (List Bool))
    (h : q ∈ actualOrdinaryPreorderPortPaths t) :
    ∃ j : ℕ, j < (ordinaryMarkedWordReadout t.val.val).length ∧
      (actualOrdinaryPreorderPortPaths t)[j]? = some q := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  have hJ := (List.getElem?_eq_some_iff.mp hj).1
  have hLen := congrArg List.length (actualOrdinaryPreorderPortPaths_map_length t)
  rw [List.length_map, (actualOrdinaryPreorderDepthWord_ladder t).1,
    ← ordinaryMarkedWordReadout_map_fst, List.length_map] at hLen
  exact ⟨j, hLen ▸ hJ, hj⟩

/-- Given good errors at the actual ordinary entries, at the matching
ordinary exits, and within each retained patch, a single actual
ordinary grid point controls both errors at each physical visit. -/
theorem actualOrdinaryPhysicalVisit_end_has_arity_grid
    (v : OrdinaryExplorationTree) (i : Fin (finiteContourEdgeVisits v.val.val).length)
    (patchError arityError clockError : ℝ)
    (hPatch : ∀ (u : OrdinaryExplorationTree) (p : List (List Bool)),
      p ∈ actualOrdinaryPreorderPortPaths v →
      treeAfter (decode v.val.val.1 v.val.val.2) p.flatten =
        some (decode u.val.val.1 u.val.val.2) →
      (ordinaryRootPhysicalVisitCount u.val.val : ℝ) ≤ patchError)
    (hEntry : ∀ (j : ℕ) (hJ : j < (ordinaryMarkedWordReadout v.val.val).length)
      (p : List (List Bool)), (actualOrdinaryPreorderPortPaths v)[j]? = some p →
      |actualOrdinaryPhysicalEntryTime v.val.val p.flatten -
        (actualMarkedBridgeArityGridTime hJ.le : ℝ)| ≤ clockError)
    (hExit : ∀ (j : ℕ) (p : List (List Bool)) (u : OrdinaryExplorationTree)
      (before after : List (ℕ × ℕ)), (actualOrdinaryPreorderPortPaths v)[j]? = some p →
      treeAfter (decode v.val.val.1 v.val.val.2) p.flatten =
        some (decode u.val.val.1 u.val.val.2) →
      before.length = j →
      ordinaryMarkedWordReadout v.val.val = before ++ ordinaryMarkedWordReadout u.val.val ++ after →
      |actualOrdinaryPhysicalExitTime v.val.val p.flatten -
        ((j + (ordinaryMarkedWordReadout u.val.val).length : ℕ) : ℝ) /
          (ordinaryMarkedWordReadout v.val.val).length| ≤ clockError)
    (hArity : ∀ (j : ℕ) (hJ : j < (ordinaryMarkedWordReadout v.val.val).length)
      (p : List (List Bool)), (actualOrdinaryPreorderPortPaths v)[j]? = some p →
      |(p.flatten.length : ℝ) -
        (actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean) *
          (Real.sqrt ((ordinaryMarkedWordReadout v.val.val).length : ℝ) *
          originalOrdinaryTreeArityPath v.val.val (actualMarkedBridgeArityGridTime hJ.le))|
      ≤ arityError) :
    ∃ (k : ℕ) (hK : k ≤ (ordinaryMarkedWordReadout v.val.val).length),
      dist (physicalVisitEndTime v.val.val i) (actualMarkedBridgeArityGridTime hK) ≤
        patchError / (finiteContourEdgeVisits v.val.val).length + clockError ∧
      dist (finiteNormalizedContourHeight v.val.val (physicalVisitEndTime v.val.val i))
        (originalOrdinaryVisitScaledArityPath v.val.val (actualMarkedBridgeArityGridTime hK)) ≤
        (patchError + arityError +
          |actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean| + 1) /
          Real.sqrt ((v.val.val.1.numLeaves : ℝ) + 1) := by
  let t := v.val.val
  let T := decode t.1 t.2
  let c := actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean
  let w := ordinaryMarkedWordReadout t
  let S := Real.sqrt ((t.1.numLeaves : ℝ) + 1)
  let D := (finiteContourEdgeVisits t).length
  let endTime := physicalVisitEndTime t i
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hS : 0 < S := by dsimp [S]; positivity
  obtain ⟨u, p, b, hp, hRoot, hTime, hHeight, hBound⟩ :=
    actualOrdinaryPhysicalVisit_near_same_patch_boundary_height v i 1 ⟨zero_le_one, le_rfl⟩
  have hW := hPatch u p hp hRoot
  have hTime' : |(endTime : ℝ) - (b : ℝ) / D| ≤ patchError / D := by
    change |((i.val : ℝ) + 1) / D - (b : ℝ) / D| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hTime.trans hW) hD.le
  have hNorm : finiteNormalizedContourHeight t endTime =
      contourHeightAt T ((i.val : ℝ) + 1) / S := by
    change S⁻¹ * contourHeightAt T ((D : ℝ) * (((i.val : ℝ) + 1) / D)) = _
    rw [mul_comm (D : ℝ), div_mul_cancel₀ _ hD.ne']
    ring
  have hScale (s : I) : originalOrdinaryVisitScaledArityPath t s =
      (c * (Real.sqrt (w.length : ℝ) * originalOrdinaryTreeArityPath t s)) / S := by
    change (c * (Real.sqrt (w.length : ℝ) / S)) * originalOrdinaryTreeArityPath t s = _
    ring
  suffices hGrid : ∃ (k : ℕ) (hK : k ≤ w.length),
      |(b : ℝ) / D - (actualMarkedBridgeArityGridTime hK : ℝ)| ≤ clockError ∧
      |contourHeightAt T (b : ℝ) -
        c * (Real.sqrt (w.length : ℝ) *
          originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hK))| ≤
        arityError + |c| + 1 by
    obtain ⟨k, hK, hClock, hAr⟩ := hGrid
    refine ⟨k, hK, ?_, ?_⟩
    · rw [Subtype.dist_eq, Real.dist_eq]
      exact (abs_sub_le (endTime : ℝ) ((b : ℝ) / D)
        (actualMarkedBridgeArityGridTime hK : ℝ)).trans (add_le_add hTime' hClock)
    · rw [Real.dist_eq, hNorm, hScale, ← sub_div, abs_div, abs_of_pos hS]
      apply div_le_div_of_nonneg_right _ hS.le
      have h := abs_sub_le (contourHeightAt T ((i.val : ℝ) + 1))
        (contourHeightAt T (b : ℝ))
        (c * (Real.sqrt (w.length : ℝ) *
          originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hK)))
      have hH : |contourHeightAt T ((i.val : ℝ) + 1) - contourHeightAt T (b : ℝ)| ≤
        patchError := hHeight.trans hW
      linarith only [h, hH, hAr]
  rcases hBound with hB | ⟨j, hChild, hB⟩
  · obtain ⟨k, hK, hk⟩ := ordinaryPreorder_position v p hp
    refine ⟨k, hK.le, ?_, ?_⟩
    · rw [hB, Nat.cast_add, Nat.cast_one]
      exact hEntry k hK p hk
    · have hRoot' : (treeAfter T p.flatten).isSome := by
        have h : treeAfter T p.flatten = some (decode u.val.val.1 u.val.val.2) := hRoot
        rw [h]
        trivial
      rw [hB, Nat.cast_add, Nat.cast_one, contourHeightAt_entryIndex_endpoint T _ hRoot']
      have hAr := hArity k hK p hk
      have hAdd : |(p.flatten.length : ℝ) + 1 -
          c * (Real.sqrt (w.length : ℝ) *
            originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hK.le))| ≤
          |(p.flatten.length : ℝ) -
            c * (Real.sqrt (w.length : ℝ) *
              originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hK.le))| + 1 := by
        rw [add_sub_right_comm]
        simpa only [abs_one] using abs_add_le
          ((p.flatten.length : ℝ) -
            c * (Real.sqrt (w.length : ℝ) *
              originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hK.le))) 1
      exact hAdd.trans (by linarith only [hAr, abs_nonneg c])
  · let r := ordinaryRootReadout u.val.val
    let a := ordinaryRootBlackChildAddress r j
    let q := p ++ [a]
    obtain ⟨k, hK, hk⟩ := ordinaryPreorder_position v q hChild
    obtain ⟨z, before, after, hZ, hBefore, hWord⟩ :=
      actualOrdinaryPreorderPortPaths_subtree_marked_block v k q hk
    let m := k + (ordinaryMarkedWordReadout z.val.val).length
    have hm : m ≤ w.length := by
      change m ≤ (ordinaryMarkedWordReadout v.val.val).length
      rw [hWord, List.length_append, List.length_append]
      dsimp [m]
      omega
    have hAddr : q.flatten = p.flatten ++ a := by simp [q, List.flatten_append]
    refine ⟨m, hm, ?_, ?_⟩
    · rw [hB, Nat.cast_add, Nat.cast_one]
      change |actualOrdinaryPhysicalExitTime t (p.flatten ++ a) - (m : ℝ) / w.length| ≤ _
      rw [← hAddr]
      exact hExit k q z before after hk hZ hBefore hWord
    · rw [hB, Nat.cast_add, Nat.cast_one, ← hAddr, contourHeightAt_exitIndex_endpoint hZ]
      have hNat : 0 < w.length := Nat.zero_lt_of_lt hK
      have hSqrt : 0 < Real.sqrt (w.length : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNat)
      have hWalk := ordinaryArityWalkAt_marked_subtree_end v z before after hWord
      rw [hBefore] at hWalk
      have hArExit : c * (Real.sqrt (w.length : ℝ) *
          originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hm)) =
        c * (Real.sqrt (w.length : ℝ) *
          originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hK.le)) - c := by
        rw [originalOrdinaryTreeArityPath_grid t m hNat hm,
          originalOrdinaryTreeArityPath_grid t k hNat hK.le]
        change c * (Real.sqrt (w.length : ℝ) * ((Real.sqrt (w.length : ℝ))⁻¹ *
          (ordinaryArityWalkAt (w.map Prod.fst) m : ℝ))) =
            c * (Real.sqrt (w.length : ℝ) * ((Real.sqrt (w.length : ℝ))⁻¹ *
              (ordinaryArityWalkAt (w.map Prod.fst) k : ℝ))) - c
        have hWalk' : ordinaryArityWalkAt (w.map Prod.fst) m =
            ordinaryArityWalkAt (w.map Prod.fst) k - 1 := hWalk
        rw [hWalk', Int.cast_sub, Int.cast_one]
        field_simp [hSqrt.ne']
      rw [hArExit, sub_sub_eq_add_sub, add_sub_right_comm]
      exact (abs_add_le _ _).trans (by linarith only [hArity k hK q hk])

end WP.V5.Brownian.BC.OrdinaryOffspring
