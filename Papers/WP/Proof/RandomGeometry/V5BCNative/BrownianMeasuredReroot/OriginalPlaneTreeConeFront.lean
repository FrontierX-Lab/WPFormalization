import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeBounds

/-! The last corner of a discarded tree moves strictly forward as
successive labels are requested. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def front : Forest → ℤ → ℤ → ℤ → ℕ
  | .nil, _, _, _ => 0
  | .node i l r, x, s, k =>
    if k ≤ next l (offspring x i) s then
      2 * l.numNodes + 2 + front r x (next l (offspring x i) s) k
    else if offspring x i = s then 1 + 2 * l.numNodes else 1 + front l (offspring x i) s k

theorem front_le (t : Forest) (x s k : ℤ) :
    front t x s k ≤ 2 * t.numNodes := by
  induction t generalizing x s with
  | nil => simp [front]
  | node i l r ih₁ ih₂ =>
    have h₁ := ih₁ (offspring x i) s
    have h₂ := ih₂ x (next l (offspring x i) s)
    rw [front, BinaryTree.numNodes]
    split_ifs <;> omega

theorem front_pos {t : Forest} {x s k : ℤ} (h : scan t x s < k) (hk : k ≤ s) :
    0 < front t x s k := by
  cases t with
  | nil => rw [scan] at h; omega
  | node i l r => rw [front]; split_ifs <;> omega

theorem front_lt {t : Forest} {x s k j : ℤ} (h : scan t x s < k)
    (hk : k < j) (hj : j ≤ s) : front t x s j < front t x s k := by
  induction t generalizing x s with
  | nil => rw [scan] at h; omega
  | node i l r ih₁ ih₂ =>
    rw [scan_node] at h
    rw [front, front]
    by_cases hn : j ≤ next l (offspring x i) s
    · rw [ite_eq_left hn, ite_eq_left (hk.le.trans hn)]
      exact Nat.add_lt_add_left (ih₂ h hn) _
    rw [ite_eq_right hn]
    by_cases ht : k ≤ next l (offspring x i) s
    · rw [ite_eq_left ht]
      have := front_le l (offspring x i) s j
      split <;> omega
    rw [ite_eq_right ht]
    have hy : offspring x i ≠ s := by
      intro he
      rw [next, ite_eq_left he] at ht
      omega
    rw [ite_eq_right hy, ite_eq_right hy]
    rw [next, ite_eq_right hy] at ht
    exact Nat.add_lt_add_left (ih₁ (lt_of_not_ge ht) hj) _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
