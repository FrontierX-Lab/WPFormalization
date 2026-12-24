import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVervaat
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstVisitTime

/-! The contour of the recovered shape is read directly from the
endpoint-centred bridge, with an exact deterministic correction at each slot. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open WP.V5.Brownian.BC DyckStep

variable {m : ℕ}

local notation "Slot" => Fin (2 * m + 1)

theorem completed_height (q : PlaneShape m) (k : Slot) :
    (completed q).height k.val = (planeDyckPrefixHeight q.val k.val : ℤ) := by
  have hk : k.val ≤ q.val.toList.length := by
    rw [← q.val.two_mul_semilength_eq_length, q.property]
    exact Nat.le_of_lt_succ k.isLt
  unfold height
  rw [show (completed q).val = q.val.toList ++ [D] from rfl,
    List.take_append_of_le_length hk, planeDyckPrefixHeight,
    Nat.cast_sub (q.val.count_D_le_count_U k.val)]

/-- This is the original Dyck height, with the extra closing step omitted. -/
theorem vervaat_height (w : OddBridge m) (k : Slot) :
    (planeDyckPrefixHeight (vervaat m w).1.val k.val : ℤ) =
      bridgeCyclicPrefix (fun j : Slot => w.height j.val)
        (vervaat m w).2 ((vervaat m w).2 + k) := by
  rw [← height_rotate, vervaat_rotate, completed_height]

def time (k : Slot) : ℝ := (k.val : ℝ) / (2 * m + 1)

theorem time_bounds (k : Slot) : 0 ≤ time k ∧ time k < 1 := by
  unfold time
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast k.isLt)⟩

/-- Add back the exact lost unit at constant speed before rotating the bridge. -/
def centeredHeight (w : OddBridge m) (k : Slot) : ℝ := (w.height k.val : ℝ) + time k

private theorem centered_shift (w : OddBridge m) (i j : Slot) :
    w.centeredHeight (i + j) - w.centeredHeight i =
      ((bridgeCyclicPrefix (fun k : Slot => w.height k.val) i (i + j) : ℤ) : ℝ) + time j := by
  have hm : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hSum : (i + j).val = (i.val + j.val) % (2 * m + 1) := rfl
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val + j.val < 2 * m + 1
  · rw [Nat.mod_eq_of_lt h] at hSum
    have hOrd : i ≤ i + j := Fin.le_def.mpr (by omega)
    have ht : time (i + j) = time i + time j := by
      unfold time
      rw [hSum, Nat.cast_add, add_div]
    rw [centeredHeight, centeredHeight, ht, bridgeCyclicPrefix, ite_eq_left hOrd, Int.cast_sub]
    ring
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hSum
    have hOrd : ¬ i ≤ i + j := by rw [Fin.le_def]; omega
    have he : ((i + j).val : ℝ) + (2 * m + 1) = i.val + (j.val : ℝ) :=
      by exact_mod_cast (show (i + j).val + (2 * m + 1) = i.val + j.val by omega)
    have ht : time (i + j) = time i + time j - 1 := by
      unfold time
      field_simp
      linarith
    rw [centeredHeight, centeredHeight, ht, bridgeCyclicPrefix, ite_eq_right hOrd,
      Int.cast_sub, Int.cast_sub, Int.cast_one]
    ring

/-- An exact comparison with the continuous cyclic shift at every grid point. -/
theorem centered_vervaat_grid (w : OddBridge m) (j : Slot) :
    w.centeredHeight ((vervaat m w).2 + j) - w.centeredHeight (vervaat m w).2 =
      (planeDyckPrefixHeight (vervaat m w).1.val j.val : ℝ) + time j := by
  rw [centered_shift, ← vervaat_height, Int.cast_natCast]

/-- Removing the endpoint drift also resolves any tie in the old minimum. -/
theorem centered_minimum_unique (w : OddBridge m) (j : Slot) (hj : j ≠ (vervaat m w).2) :
    w.centeredHeight (vervaat m w).2 < w.centeredHeight j := by
  let i := j - (vervaat m w).2
  have hi : i ≠ 0 := sub_ne_zero.mpr hj
  have hi' : 0 < (i.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  have ht : 0 < time i := by unfold time; positivity
  have hH := w.centered_vervaat_grid i
  rw [show (vervaat m w).2 + i = j from add_sub_cancel _ _] at hH
  rw [← sub_pos, hH]
  positivity

/-- The deterministic error is strictly below one rescaled step. -/
theorem centered_grid_error (w : OddBridge m) (j : Slot) (a : ℝ) (ha : 0 < a) :
    |a * (w.centeredHeight ((vervaat m w).2 + j) - w.centeredHeight (vervaat m w).2) -
      a * planeDyckPrefixHeight (vervaat m w).1.val j.val| < a := by
  rw [centered_vervaat_grid, mul_add, add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg ha.le (time_bounds j).1)]
  exact mul_lt_of_lt_one_right ha (time_bounds j).2

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
