import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallChain

/-! In the presence of the first-hit constraint, the ordered forest can be
uniquely decomposed into a left part, the selected edge, its child, and the
right residual forest. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem graft_size (l : Forest) (i : Fin 3) (t r : Forest) :
    (graft l i t r).numNodes = l.numNodes + t.numNodes + r.numNodes + 1 := by
  induction l with
  | nil => simp [graft, BinaryTree.numNodes]
  | node j u v _ ih => rw [graft, BinaryTree.numNodes, BinaryTree.numNodes, ih]; omega

theorem graft_weight (l : Forest) (i : Fin 3) (t r : Forest) :
    treeWeight (graft l i t r) = treeWeight l * treeWeight t * treeWeight r / 12 := by
  simp only [treeWeight, graft_size, pow_succ, pow_add]
  ring

theorem graft_unique {x y : ℤ} {l l' : Forest} {i i' : Fin 3} {t r t' r' : Forest}
    (hl : y < floorLabel l x) (hl' : y < floorLabel l' x)
    (ht : floorLabel t (offspring x i) ≤ y) (ht' : floorLabel t' (offspring x i') ≤ y)
    (he : graft l i t r = graft l' i' t' r') :
    l = l' ∧ i = i' ∧ t = t' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simpa [graft] using he
    | node j u v =>
      rw [graft, graft] at he
      obtain ⟨rfl, rfl, _⟩ := BinaryTree.node.inj he
      rw [floorLabel] at hl'
      omega
  | node j u v _ ih =>
    cases l' with
    | nil =>
      rw [graft, graft] at he
      obtain ⟨rfl, rfl, _⟩ := BinaryTree.node.inj he
      rw [floorLabel] at hl
      omega
    | node k p q =>
      rw [graft, graft] at he
      obtain ⟨rfl, rfl, hij⟩ := BinaryTree.node.inj he
      rw [floorLabel] at hl hl'
      obtain ⟨rfl, h⟩ := ih (l' := q) (by omega) (by omega) hij
      exact ⟨rfl, h⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
