import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeFront

/-! Every frontier in the actual contour has the requested label.
Changing representatives of a low point cannot cross that frontier. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {a d A : ℕ} {t : Forest} {x s k : ℤ}

theorem Region.child {l r : Forest} {i : Fin 3} (h : Region c a d k A (.node i l r) x)
    (hx : k < x) :
    Region c a d k (A + 1) l (offspring x i) ∧
    Region c a d k (A + 1 + 2 * l.numNodes + 1) r x := by
  change Region c a d k A (Width.graft .nil i l r) x at h
  simpa only [BinaryTree.numNodes, Nat.mul_zero, Nat.add_zero] using h.graft hx

theorem Region.first (h : Region c a d k A t x) : c.label (c.corner A) = x := by
  have he := (h.2.2.1 0 (by rw [sites_size]; omega)).1
  rwa [Nat.add_zero, sites_first] at he

theorem Region.last (h : Region c a d k A t x) :
    c.label (c.corner (A + 2 * t.numNodes)) = x := by
  have he := (h.2.2.1 (2 * t.numNodes) (by rw [sites_size]; omega)).1
  rwa [sites_last] at he

theorem Region.front (h : Region c a d k A t x) (hx : s < x)
    (hc : scan t x s < k) (hk : k ≤ s) :
    c.label (c.corner (A + Width.front t x s k)) = k ∧
    Anchor c a d k (A + Width.front t x s k + 1) := by
  induction t generalizing x s A with
  | nil => rw [scan] at hc; omega
  | node i l r ih₁ ih₂ =>
    rw [scan_node] at hc
    obtain ⟨hl, hr⟩ := h.child (hk.trans_lt hx)
    rw [Width.front]
    split
    next hn =>
      rw [show A + (2 * l.numNodes + 2 + Width.front r x (next l (offspring x i) s) k) =
        A + 1 + 2 * l.numNodes + 1 + Width.front r x (next l (offspring x i) s) k by omega]
      exact ih₂ hr ((next_le _ _ _).trans_lt hx) hc hn
    next hn =>
      split
      next hy =>
        rw [next, ite_eq_left hy] at hn
        rw [← Nat.add_assoc]
        exact ⟨hl.last.trans (by omega), hl.2.2.2.2⟩
      next hy =>
        rw [next, ite_eq_right hy] at hn
        rw [← Nat.add_assoc]
        exact ih₁ hl (by unfold offspring at *; omega) (lt_of_not_ge hn) hk

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
