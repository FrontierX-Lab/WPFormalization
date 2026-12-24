import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeOrders

/-! Low marks and all intermediate contour labels stay within the allowed
vertical margin up to each frontier. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {V : Type} {c : CyclicLabelledContour V} {a d A : ℕ}
variable {t : Forest} {x s k L b : ℤ}

theorem Region.front_floor (h : Region c a d k A t x) (hx : s < x)
    (hc : scan t x s < k) (hk : k ≤ s) (hk' : L ≤ k)
    (hs : smoothScan t x s L b) (hb : 0 < b) {u : ℕ} (hu : A ≤ u)
    (hu' : u ≤ A + Width.front t x s k) : k - b < c.label (c.corner u) := by
  induction t generalizing x s A with
  | nil => rw [scan] at hc; omega
  | node i l r ih₁ ih₂ =>
    rw [scan_node] at hc
    obtain ⟨hl, hr⟩ := h.child (hk.trans_lt hx)
    by_cases he : u = A
    · rw [he, h.first]; omega
    rw [Width.front] at hu'
    split at hu'
    next hn =>
      by_cases hv : u ≤ A + 1 + 2 * l.numNodes
      · exact (hs.past hx hb hk' hn).trans_le (hl.2.2.1.floor (by omega) hv)
      exact ih₂ hr ((next_le _ _ _).trans_lt hx) hc hn hs.right (by omega) (by omega)
    next hn =>
      split at hu'
      next hy =>
        rw [next, ite_eq_left hy] at hn
        exact lt_of_le_of_lt (by omega : k - b ≤ s - b)
          ((hs.here hy (by omega)).trans_le (hl.2.2.1.floor (by omega) (by omega)))
      next hy =>
        rw [next, ite_eq_right hy] at hn
        exact ih₁ hl (by unfold offspring at *; omega) (lt_of_not_ge hn) hk (hs.left hy)
          (by omega) (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
