import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityLengthMixture
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingWalk
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityGridMinimum

/-! At the original grid, the continuous arity path reads the number
of right siblings along the actual ordinary ancestry. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common Common.Followup VertexRoot StarFactor WP.V5.Brownian.BC.Geometry

private theorem markedList_bridge_walk (w : List (ℕ × ℕ)) (i : ℕ) (hi : i ≤ w.length)
    [NeZero w.length] :
    bridgeWordWalk (ordinaryMarkedIncrement (fun j : Fin w.length => w[j.val])) i =
      ordinaryArityWalkAt (w.map Prod.fst) i := by
  unfold ordinaryArityWalkAt offspringIncrementSum
  have hList : (((w.map Prod.fst).take i).map (fun a : ℕ => (a : ℤ) - 1)) =
      List.ofFn (fun j : Fin i => ((w[j.val]'(j.isLt.trans_le hi)).1 : ℤ) - 1) := by
    apply List.ext_getElem
    · simp [List.length_take, min_eq_left hi]
    · intro j hj hk
      simp
  rw [hList, List.sum_ofFn]
  unfold bridgeWordWalk
  rw [← Fin.sum_univ_eq_sum_range (fun j => ordinaryMarkedIncrement
    (fun k : Fin w.length => w[k.val]) (Fin.ofNat w.length j)) i]
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt.trans_le hi
  simp [ordinaryMarkedIncrement, Fin.ofNat, Nat.mod_eq_of_lt hj]

private theorem real_arity_partialSum_eq_cast {n : ℕ} (x : Fin n → ℕ × ℕ) (i : ℕ) :
    actualMarkedBridgeArityPartialSum x i = (actualMarkedBridgeIntegerArityPartialSum x i : ℝ) := by
  unfold actualMarkedBridgeArityPartialSum actualMarkedBridgeIntegerArityPartialSum
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < i <;> simp [hj, actualBCMarkedOffspringStep]

/-- At grid position i/n, the original continuous arity path is the
original integer prefix walk divided by the square root of n. -/
theorem originalOrdinaryTreeArityPath_grid (t : FiniteTree) (i : ℕ)
    (hN : 0 < (ordinaryMarkedWordReadout t).length)
    (hi : i ≤ (ordinaryMarkedWordReadout t).length) :
    originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hi) =
      (Real.sqrt ((ordinaryMarkedWordReadout t).length : ℝ))⁻¹ *
        (ordinaryArityWalkAt ((ordinaryMarkedWordReadout t).map Prod.fst) i : ℝ) := by
  let w := ordinaryMarkedWordReadout t
  let x (j : Fin w.length) := w[j.val]
  let _ : NeZero w.length := ⟨hN.ne'⟩
  have hPath : originalOrdinaryTreeArityPath t = actualMarkedWordArityPath x := by
    change originalOrdinaryMarkedListArity w.length w = _
    unfold originalOrdinaryMarkedListArity
    congr 1
    funext j
    simp [x, j.isLt]
  rw [hPath, actualMarkedWordArityPath_grid hN hi, actualMarkedBridgeArityGridHeight,
    real_arity_partialSum_eq_cast, actualMarkedBridgeIntegerArityPartialSum_eq_walk x hi,
    markedList_bridge_walk w i hi]

/-- The original continuous arity path and ladder depth read the sum and
length of the same actual ancestry list at an original ordinary vertex. -/
theorem originalOrdinaryTreeArityPath_grid_ancestry (t : OrdinaryExplorationTree) (i : ℕ)
    (hi : i < (ordinaryMarkedWordReadout t.val.val).length) :
    ∃ q, (actualOrdinaryRightSiblingPaths t)[i]? = some q ∧
      originalOrdinaryTreeArityPath t.val.val (actualMarkedBridgeArityGridTime hi.le) =
        (Real.sqrt ((ordinaryMarkedWordReadout t.val.val).length : ℝ))⁻¹ * (q.sum : ℝ) ∧
      q.length =
        ordinaryArityLadderCount ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) i := by
  obtain ⟨q, hq, hS, hL⟩ := actualOrdinaryMarkedWordReadout_rightSibling_walk_depth t i hi
  refine ⟨q, hq, ?_, hL⟩
  rw [originalOrdinaryTreeArityPath_grid _ _ (Nat.zero_lt_of_lt hi) hi.le, ← hS]
  simp only [Int.cast_natCast]

end WP.V5.Brownian.BC.OrdinaryOffspring
