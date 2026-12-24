import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVervaatGrid
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeCyclicInterpolation

/-! Realize the odd bridge in the continuous circular rotation used by the
original arity walk. Only the coordinates of the word are shared here. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open DyckStep WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring
open scoped unitInterval

variable {m : ℕ}

local notation "Slot" => Fin (2 * m + 1)
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A binary arity word whose Łukasiewicz increments are the old signed steps. -/
def arityWord (w : OddBridge m) (i : Slot) : ℕ × ℕ :=
  if w.val[i.val]'(i.isLt.trans_eq w.property.1.symm) = U then (2, 0) else (0, 0)

theorem arityWord_partial (w : OddBridge m) (k : ℕ) (hk : k ≤ 2 * m + 1) :
    actualMarkedBridgeIntegerArityPartialSum w.arityWord k = w.height k := by
  unfold actualMarkedBridgeIntegerArityPartialSum height
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' := Nat.lt_of_succ_le hk
    let j : Slot := ⟨k, hk'⟩
    let f (i : Slot) := (actualBCMarkedOffspringStep (w.arityWord i)).1
    have h (i : Slot) :
        (if i.val < k + 1 then f i else 0) =
        (if i.val < k then f i else 0) + if i = j then f j else 0 := by
      by_cases e : i = j
      · subst i
        simp [j]
      · have hn : i.val ≠ k := fun h => e (Fin.ext h)
        simp only [ite_eq_right e, add_zero, show i.val < k + 1 ↔ i.val < k by omega]
    change (∑ i : Slot, if i.val < k + 1 then f i else 0) = _
    specialize ih hk'.le
    change (∑ i : Slot, if i.val < k then f i else 0) = _ at ih
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have hl := hk'.trans_eq w.property.1.symm
    rw [List.take_succ_eq_append_getElem hl, List.count_append, List.count_append]
    unfold f actualBCMarkedOffspringStep arityWord j
    cases he : w.val[k] <;> simp <;> omega

theorem arityWord_terminal (w : OddBridge m) : (actualMarkedWordSum w.arityWord).1 = -1 := by
  have h := (w.arityWord_partial _ le_rfl).trans w.prefix_terminal
  simp only [actualMarkedBridgeIntegerArityPartialSum, Fin.isLt, ite_true] at h
  simpa only [actualMarkedWordSum, Prod.fst_sum] using h

theorem arityWord_selector (w : OddBridge m) :
    actualMarkedBridgeGoodRotation (Nat.succ_pos _) w.arityWord = (vervaat m w).2 := by
  have h := actualMarkedBridgeGoodRotation_spec (Nat.succ_pos _) w.arityWord
  have hp : (fun i : Slot => actualMarkedBridgeIntegerArityPartialSum w.arityWord i.val) =
      (fun i : Slot => w.height i.val) := funext fun i => w.arityWord_partial _ i.isLt.le
  rw [hp] at h
  exact (bridge_existsUnique_nonnegative_rotation (Nat.succ_pos _) _).unique h
    ((bridgeCyclicPrefix_nonneg_iff_firstMinimum _ _).mpr w.vervaat_minimum)

theorem arityWord_rotate (w : OddBridge m) (k : Slot) :
    actualMarkedBridgeRotateWord k w.arityWord = (w.rotate k.val).arityWord := by
  funext i
  unfold actualMarkedBridgeRotateWord arityWord rotate
  simp only [List.getElem_rotate]
  have h : (k + i).val = (i.val + k.val) % w.val.length := by
    rw [w.property.1, add_comm i.val]
    rfl
  simp only [h]

def rootedPath (w : OddBridge m) : C(I, ℝ) × AddCircle (1 : ℝ) :=
  actualMarkedBridgeCycleRootedPath (Nat.succ_pos _) w.arityWord

def centeredShapePath (q : PlaneShape m) : C(I, ℝ) :=
  actualArityBridgeEndpointCentered (actualMarkedWordArityPath (completed q).arityWord)

/-- This is an equality of continuous paths over the entire unit interval. -/
theorem rootedPath_rotate (w : OddBridge m) :
    Function.uncurry actualArityBridgeCircularRotation w.rootedPath =
      centeredShapePath (vervaat m w).1 := by
  rw [rootedPath, ← actualMarkedBridgeGoodWordCenteredPath_eq_rotation _ _ w.arityWord_terminal,
    actualMarkedBridgeGoodWordCenteredPath, arityWord_selector, arityWord_rotate,
    vervaat_rotate, centeredShapePath]

theorem rootedPath_gap (w : OddBridge m) :
    actualArityBridgeCircularGap w.rootedPath ≤ 2 * (Real.sqrt (↑(2 * m + 1 : ℕ)))⁻¹ :=
  actualMarkedBridgeCycleRootedPath_gap _ _ w.arityWord_terminal

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
