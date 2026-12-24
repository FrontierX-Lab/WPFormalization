import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineFloor

/-! Explore a forest in contour order up to the first vertex hitting zero.
At an ancestor whose label is above the cutoff, test the residual forest
on the right with the predicate Q. Survival means that every test failed. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

def survives (Q : ℤ → Forest → Prop) (L : ℤ) : Forest → ℤ → Prop
  | .nil, x => x ≤ 0
  | .node i l r, x =>
    if x ≤ L then floorLabel (.node i l r) x ≤ 0
    else (survives Q L l (offspring x i) ∧ Q x r) ∨
      (0 < floorLabel l (offspring x i) ∧ survives Q L r x)

theorem survives_floor {Q : ℤ → Forest → Prop} {L x : ℤ} {t : Forest}
    (h : survives Q L t x) : floorLabel t x ≤ 0 := by
  induction t generalizing x with
  | nil => exact h
  | node i l r hl hr =>
    rw [survives] at h
    split at h
    · exact h
    · rw [floorLabel]
      rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact (min_le_left _ _).trans (hl h)
      · exact (min_le_right _ _).trans (hr h)

open Classical in
def markedMass (P : Forest → Prop) (t : Forest) := if P t then treeWeight t else 0

def restrictedTotal (P : Forest → Prop) (n : ℕ) := ∑ t ∈ trees n, markedMass P t

theorem marked_nonneg (P : Forest → Prop) (t : Forest) : 0 ≤ markedMass P t := by
  unfold markedMass
  split
  · exact (treeWeight_pos t).le
  · exact le_rfl

theorem restricted_nonneg (P : Forest → Prop) (n : ℕ) : 0 ≤ restrictedTotal P n :=
  Finset.sum_nonneg fun t _ => marked_nonneg P t

theorem restricted_le {P : Forest → Prop} {b : ℝ} (h : HasSum (markedMass P) b) (n : ℕ) :
    restrictedTotal P n ≤ b := by
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun t _ => marked_nonneg P t)

theorem restricted_floor (x : ℤ) (n : ℕ) :
    restrictedTotal (fun t => 0 < floorLabel t x) n ≤ base (x - 1) := by
  apply restricted_le
  exact (floor_mass x).congr_fun fun t => by simp [markedMass]

def survivingMass (Q : ℤ → Forest → Prop) (L : ℤ) (n : ℕ) (x : ℤ) :=
  restrictedTotal (fun t => survives Q L t x) n

theorem surviving_le_hit (Q : ℤ → Forest → Prop) (L : ℤ) (n : ℕ) (x : ℤ) :
    survivingMass Q L n x ≤ hitMass x := by
  refine le_trans (b := restrictedTotal (fun t => floorLabel t x ≤ 0) n) ?_ ?_
  · refine Finset.sum_le_sum ?_
    intro t _
    unfold markedMass
    split
    · next h => rw [ite_eq_left (survives_floor h)]
    · split
      · exact (treeWeight_pos t).le
      · exact le_rfl
  · apply restricted_le
    exact (hit_mass x).congr_fun fun t => by simp [markedMass]

private theorem node_split (Q : ℤ → Forest → Prop) {L x : ℤ} (hx : L < x)
    (i : Fin 3) (l r : Forest) :
    markedMass (fun t => survives Q L t x) (.node i l r) =
      (markedMass (fun t => survives Q L t (offspring x i)) l * markedMass (Q x) r +
        markedMass (fun t => 0 < floorLabel t (offspring x i)) l *
          markedMass (fun t => survives Q L t x) r) / 12 := by
  classical
  by_cases h : survives Q L l (offspring x i)
  · by_cases hq : Q x r <;>
      simp [markedMass, survives, not_le.mpr hx, h, hq, not_lt.mpr (survives_floor h),
        node_weight]
  · by_cases h' : 0 < floorLabel l (offspring x i)
    · by_cases hr : survives Q L r x <;>
        simp [markedMass, survives, not_le.mpr hx, h, h', hr, node_weight]
    · simp [markedMass, survives, not_le.mpr hx, h, h']

private def pairTree (u : Fin 3 × Forest × Forest) : Forest := .node u.1 u.2.1 u.2.2

private theorem pairTree_inj : Function.Injective pairTree := by
  rintro ⟨i, l, r⟩ ⟨j, a, b⟩ h
  simpa [pairTree] using h

theorem surviving_step (Q : ℤ → Forest → Prop) {L x : ℤ} (hL : 0 ≤ L) (hx : L < x) (n : ℕ) :
    survivingMass Q L (n + 1) x =
      ((∑ i : Fin 3, survivingMass Q L n (offspring x i)) * restrictedTotal (Q x) n +
        (∑ i : Fin 3, restrictedTotal (fun t => 0 < floorLabel t (offspring x i)) n) *
          survivingMass Q L n x) / 12 := by
  have hn : (BinaryTree.nil : Forest) ∉ (Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree := by
    simp [pairTree]
  have he : trees (n + 1) =
      insert BinaryTree.nil ((Finset.univ ×ˢ trees n ×ˢ trees n).image pairTree) := rfl
  have hz : markedMass (fun t => survives Q L t x) .nil = 0 := by
    simp [markedMass, survives, not_le.mpr (hL.trans_lt hx)]
  rw [survivingMass, restrictedTotal, he, Finset.sum_insert hn,
    Finset.sum_image pairTree_inj.injOn, hz, zero_add, Finset.sum_product,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_product]
  simp only [pairTree, node_split Q hx, survivingMass, restrictedTotal, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
