import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReverseSum

/-! Composing scans under grafting. A fixed finite prefix makes the
first prescribed number of skipped subtrees single vertices. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem limb_graft (l : Forest) (i : Fin 3) (t r : Forest) (x s k : ℤ) (hs : k ≤ s) :
    limb (graft l i t r) x s k =
      if k ≤ scan l x s then limb (.node i t r) x (scan l x s) k else limb l x s k := by
  induction l generalizing s with
  | nil =>
    rw [graft, scan]
    rw [ite_eq_left hs]
  | node j a b _ ih =>
    rw [graft, limb, scan_node]
    conv_rhs => arg 3; rw [limb]
    by_cases hk : k ≤ next a (offspring x j) s
    · rw [ite_eq_left hk, ite_eq_left hk, ih _ hk]
    · have ht : ¬ k ≤ scan b x (next a (offspring x j) s) :=
        fun h => hk (h.trans (scan_le _ _ _))
      rw [ite_eq_right hk, ite_eq_right ht, ite_eq_right hk]

def steps : ℕ → Forest
  | 0 => .nil
  | n+1 => .node 0 .nil (.node 0 (steps n) .nil)

theorem lower_zero (x : ℤ) : offspring x 0 = x - 1 := by simp [offspring]

theorem steps_floor (n : ℕ) (x : ℤ) : floorLabel (steps n) x = x - n := by
  induction n generalizing x with
  | zero => simp [steps, floorLabel]
  | succ n ih =>
    simp only [steps, floorLabel, lower_zero, ih]
    omega

theorem steps_scan (n : ℕ) (x : ℤ) : scan (steps n) x (x - 1) = x - 1 - n := by
  induction n generalizing x with
  | zero => simp [steps, scan]
  | succ n ih =>
    rw [steps, scan_node, scan_node, scan]
    unfold next
    rw [lower_zero, ite_eq_left rfl, ite_eq_right (by omega), ih]
    omega

theorem steps_limb (n : ℕ) (x k : ℤ) :
    limb (steps n) x (x - 1) k = .nil := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [steps, limb, lower_zero]
    simp only [next, ↓reduceIte]
    split
    · rw [limb, lower_zero]
      split
      · rfl
      · rw [ite_eq_right (by omega), ih]
    · rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
