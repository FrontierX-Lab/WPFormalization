import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRecordSet

/-! Absolute indices for records inside a tracked subtree. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

def AtSite (A : ℕ) (u : Forest) (x : ℤ) (v : ℕ) (q : Site) : Prop :=
  ∃ (i : ℕ) (hi : i < (sites u x).length), v = A + i ∧ (sites u x)[i] = q

variable {V : Type} {c : CyclicLabelledContour V}
  {A v : ℕ} {x : ℤ} {u l r : Forest} {i : Fin 3} {q p : Site}

theorem AtSite.bounds (h : AtSite A u x v q) : A ≤ v ∧ v ≤ A + 2 * u.numNodes := by
  obtain ⟨j, hj, rfl, _⟩ := h
  rw [sites_size] at hj
  omega

theorem AtSite.unique (h : AtSite A u x v q) (h' : AtSite A u x v p) : q = p := by
  obtain ⟨j, _, rfl, rfl⟩ := h
  obtain ⟨k, _, he, rfl⟩ := h'
  cases Nat.add_left_cancel he
  rfl

theorem AtSite.label (h : AtSite A u x v q) (ht : Tracks c A (sites u x)) :
    c.label (c.corner v) = q.2 := by
  obtain ⟨j, hj, rfl, rfl⟩ := h
  exact (ht j hj).1

theorem AtSite.root (A : ℕ) (u : Forest) (x : ℤ) : AtSite A u x A ([], x) :=
  ⟨0, by rw [sites_size]; omega, rfl, sites_first _ _ _⟩

theorem AtSite.of_root (ht : Tracks c A (sites u x))
    (hl : A ≤ v) (hr : v ≤ A + 2 * u.numNodes) (he : c.corner A = c.corner v) :
    AtSite A u x v ([], x) := by
  have hv : v - A < (sites u x).length := by rw [sites_size]; omega
  have hj := ht 0 (by rw [sites_size]; omega)
  refine ⟨v - A, hv, (Nat.add_sub_of_le hl).symm, ?_⟩
  rw [← hj.2 (v - A) hv (by rwa [Nat.add_zero, Nat.add_sub_of_le hl])]
  exact sites_first _ _ _

theorem AtSite.split (h : AtSite A (.node i l r) x v q) :
    v = A ∧ q = ([], x) ∨
    (∃ p, AtSite (A + 1) l (offspring x i) v p ∧ q = leftSite p) ∨
      ∃ p, AtSite (A + 1 + 2 * l.numNodes + 1) r x v p ∧ q = rightSite p := by
  obtain ⟨j, hj, rfl, rfl⟩ := h
  cases j with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ j =>
    simp only [sites, List.getElem_cons_succ]
    by_cases h : j < (sites l (offspring x i)).length
    · rw [List.getElem_append_left (by simpa using h), List.getElem_map]
      exact Or.inr (Or.inl ⟨_, ⟨j, h, by omega, rfl⟩, rfl⟩)
    rw [List.getElem_append_right (by simpa using (le_of_not_gt h)), List.getElem_map]
    refine Or.inr (Or.inr ⟨_, ⟨_, _, ?_, rfl⟩, rfl⟩)
    rw [List.length_map, sites_size]
    rw [sites_size] at h
    omega

theorem AtSite.root_split (h : AtSite A (.node i l r) x v ([], x)) :
    v = A ∨ AtSite (A + 1 + 2 * l.numNodes + 1) r x v ([], x) := by
  rcases h.split with h | ⟨p, _, hp⟩ | ⟨p, ht, hp⟩
  · exact Or.inl h.1
  · exact (separate p ([], x) hp.symm).elim
  have he : p = ([], x) := rightSite_inj hp.symm
  exact Or.inr (he ▸ ht)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
