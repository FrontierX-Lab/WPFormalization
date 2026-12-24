import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallCapacity

/-! An ordered forest can be decomposed at its first or last child
reaching level zero. The two constructions use the same weight. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def side (right : Bool) (l r : Forest) : Forest := if right then r else l

variable {x : ℤ} {l l' r r' v v' : Forest} {i i' : Fin 3} {right : Bool}

theorem graft_low (l r : Forest) (ht : floorLabel v (offspring x i) ≤ 0) :
    floorLabel (graft l i v r) x ≤ 0 := by
  rw [graft_floor]
  omega

private theorem unique_last
    (hr : 0 < floorLabel r x) (hr' : 0 < floorLabel r' x)
    (ht : floorLabel v (offspring x i) ≤ 0) (ht' : floorLabel v' (offspring x i') ≤ 0)
    (he : graft l i v r = graft l' i' v' r') :
    l = l' ∧ i = i' ∧ v = v' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simpa [graft] using he
    | node j u w =>
      rw [graft, graft] at he
      have h := (BinaryTree.node.inj he).2.2
      rw [h] at hr
      exact (hr.not_ge (graft_low w r' ht')).elim
  | node j u w _ ih =>
    cases l' with
    | nil =>
      rw [graft, graft] at he
      have h := (BinaryTree.node.inj he).2.2
      rw [← h] at hr'
      exact (hr'.not_ge (graft_low w r ht)).elim
    | node k u' w' =>
      rw [graft, graft] at he
      obtain ⟨rfl, rfl, h⟩ := BinaryTree.node.inj he
      obtain ⟨rfl, h'⟩ := ih h
      exact ⟨rfl, h'⟩

theorem unique_side
    (hl : 0 < floorLabel (side right l r) x)
    (hl' : 0 < floorLabel (side right l' r') x)
    (ht : floorLabel v (offspring x i) ≤ 0) (ht' : floorLabel v' (offspring x i') ≤ 0)
    (he : graft l i v r = graft l' i' v' r') :
    l = l' ∧ i = i' ∧ v = v' ∧ r = r' := by
  cases right
  · exact graft_unique hl hl' ht ht' he
  · exact unique_last hl hl' ht ht' he

theorem select_child (right : Bool) (u : Forest) (hx : 0 < x) (hu : floorLabel u x ≤ 0) :
    ∃ (l : Forest) (i : Fin 3) (v r : Forest), 0 < floorLabel (side right l r) x ∧
      floorLabel v (offspring x i) ≤ 0 ∧ graft l i v r = u := by
  induction u with
  | nil => exact (hx.not_ge hu).elim
  | node i u w _ ih =>
    rw [floorLabel] at hu
    cases right
    · by_cases ht : floorLabel u (offspring x i) ≤ 0
      · exact ⟨.nil, i, u, w, hx, ht, rfl⟩
      obtain ⟨l, j, v, r, hl, hv, he⟩ := ih ((min_le_iff.mp hu).resolve_left ht)
      refine ⟨.node i u l, j, v, r, ?_, hv, ?_⟩
      · change 0 < floorLabel l x at hl
        change 0 < min (floorLabel u (offspring x i)) (floorLabel l x)
        exact lt_min (lt_of_not_ge ht) hl
      rw [graft, he]
    · by_cases ht : floorLabel w x ≤ 0
      · obtain ⟨l, j, v, r, hl, hv, he⟩ := ih ht
        exact ⟨.node i u l, j, v, r, hl, hv, by rw [graft, he]⟩
      exact ⟨.nil, i, u, w, lt_of_not_ge ht, (min_le_iff.mp hu).resolve_right ht, rfl⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
