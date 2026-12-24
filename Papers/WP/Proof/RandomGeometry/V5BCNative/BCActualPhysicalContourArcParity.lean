import Mathlib.Data.Nat.ModEq

/-! Whether a contour edge occurs an odd number of times between two
grid corners is independent of the choice of the seam. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

/-- The directed half-open arc between two grid corners, measured in
the original cycle of directed edge visits. -/
def contourGridArc (s t v : ℕ) : Prop :=
  if s ≤ t then s ≤ v ∧ v < t else s ≤ v ∨ v < t

/-- An edge is open at exactly one corner iff exactly one of its two
directed visits occurs on the oriented arc between the corners. -/
theorem contourGridArc_pair_parity {entry exit s t : ℕ} (h : entry ≤ exit) :
    ((entry < s ∧ s ≤ exit) ↔ ¬ (entry < t ∧ t ≤ exit)) ↔
      (contourGridArc s t entry ↔ ¬ contourGridArc s t exit) := by
  unfold contourGridArc
  split_ifs <;> omega

private theorem contourGrid_add_mod {D r k : ℕ} (hr : r < D) (hk : k < D) :
    (r + k) % D = if r + k < D then r + k else r + k - D := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : D ≤ r+k), Nat.mod_eq_of_lt (by omega)]

/-- Advancing by a specified number of grid visits from an original
corner selects exactly the corresponding initial interval in the new clock. -/
theorem contourGridArc_rotate_iff {D r i j : ℕ} (hr : r < D) (hi : i < D) (hj : j < D) :
    contourGridArc r ((r+i)%D) ((r+j)%D) ↔ j < i := by
  rw [contourGrid_add_mod hr hi, contourGrid_add_mod hr hj]
  unfold contourGridArc
  split_ifs <;> omega

end WP.V5.Brownian.BC
