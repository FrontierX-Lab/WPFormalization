import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReverseScan

/-! Isolating the discarded tree at a fixed successful label. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def limb : Forest → ℤ → ℤ → ℤ → Forest
  | .nil, _, _, _ => .nil
  | .node i l r, x, s, k =>
    if k ≤ next l (offspring x i) s then limb r x (next l (offspring x i) s) k
    else if offspring x i = s then l else limb l (offspring x i) s k

def replaceLimb : Forest → ℤ → ℤ → ℤ → Forest → Forest
  | .nil, _, _, _, _ => .nil
  | .node i l r, x, s, k, v =>
    if k ≤ next l (offspring x i) s then
      .node i l (replaceLimb r x (next l (offspring x i) s) k v)
    else if offspring x i = s then .node i v r
    else .node i (replaceLimb l (offspring x i) s k v) r

theorem scan_replace (t : Forest) (x s k : ℤ) (v : Forest) :
    scan (replaceLimb t x s k v) x s = scan t x s := by
  induction t generalizing x s with
  | nil => rfl
  | node i l r ih₁ ih₂ =>
    rw [replaceLimb]
    split
    · rw [scan_node, ih₂, scan_node]
    split
    next hy => simp only [scan_node, next, ite_eq_left hy]
    next hy => simp only [scan_node, next, ite_eq_right hy, ih₁]

theorem replace_twice (t : Forest) (x s k : ℤ) (v : Forest) :
    replaceLimb (replaceLimb t x s k v) x s k (limb t x s k) = t := by
  induction t generalizing x s with
  | nil => rfl
  | node i l r ih₁ ih₂ =>
    by_cases h : k ≤ next l (offspring x i) s
    · simp only [replaceLimb, limb, ite_eq_left h, ih₂]
    by_cases hy : offspring x i = s
    · have ht : ¬ k ≤ next v (offspring x i) s := by simpa [next, hy] using h
      simp only [replaceLimb, limb, ite_eq_right h, ite_eq_left hy, ite_eq_right ht]
    · have ht : ¬ k ≤ next (replaceLimb l (offspring x i) s k v) (offspring x i) s := by
        simpa [next, hy, scan_replace] using h
      simp only [replaceLimb, limb, ite_eq_right h, ite_eq_right hy, ite_eq_right ht, ih₁]

theorem limb_weight (t : Forest) (x s k : ℤ) :
    treeWeight t = treeWeight (replaceLimb t x s k .nil) * treeWeight (limb t x s k) := by
  induction t generalizing x s with
  | nil => simp [treeWeight, BinaryTree.numNodes, replaceLimb, limb]
  | node i l r ih₁ ih₂ =>
    by_cases h : k ≤ next l (offspring x i) s
    · rw [replaceLimb, limb, ite_eq_left h, ite_eq_left h, node_weight, node_weight,
        ih₂ x (next l (offspring x i) s)]
      ring
    rw [replaceLimb, limb, ite_eq_right h, ite_eq_right h]
    split
    · rw [node_weight, node_weight]
      simp only [show treeWeight .nil = 1 by simp [treeWeight, BinaryTree.numNodes]]
      ring
    · rw [node_weight, node_weight, ih₁ (offspring x i) s]
      ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
