import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShellSelect

/-! Stop on the ancestral line of the first or last hit of zero,
at the first vertex of label y. The terminal subtree can be replaced
by any other subtree hitting zero at the same starting label. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

abbrev Frame := Fin 3 × Forest × Forest
abbrev Frames := List Frame

def plug : Frames → Forest → Forest
  | [], t => t
  | (i, l, r) :: p, t => graft l i (plug p t) r

def weight : Frames → ℝ
  | [] => 1
  | (_, l, r) :: p => treeWeight l * weight p * treeWeight r / 12

def valid (right : Bool) (y : ℤ) : ℤ → Frames → Prop
  | x, [] => x = y
  | x, (i, l, r) :: p => y < x ∧ 0 < floorLabel (side right l r) x ∧
      valid right y (offspring x i) p

variable {x y : ℤ} {right : Bool} {p q : Frames} {t u : Forest}

theorem plug_weight (p : Frames) (t : Forest) :
    treeWeight (plug p t) = weight p * treeWeight t := by
  induction p with
  | nil => simp [plug, weight]
  | cons a p ih =>
    obtain ⟨i, l, r⟩ := a
    rw [plug, weight, graft_weight, ih]
    ring

theorem weight_nonneg (p : Frames) : 0 ≤ weight p := by
  induction p with
  | nil => exact zero_le_one
  | cons a p ih =>
    obtain ⟨i, l, r⟩ := a
    rw [weight]
    exact div_nonneg (mul_nonneg (mul_nonneg (treeWeight_pos _).le ih)
      (treeWeight_pos _).le) (by norm_num)

theorem valid.lower (hp : valid right y x p) : y ≤ x := by
  cases p with
  | nil => exact (show x = y from hp).ge
  | cons a p =>
    obtain ⟨i, l, r⟩ := a
    rw [valid] at hp
    exact hp.1.le

theorem valid.hit (hp : valid right y x p) (ht : floorLabel t y ≤ 0) :
    floorLabel (plug p t) x ≤ 0 := by
  induction p generalizing x with
  | nil => rw [valid] at hp; rwa [plug, hp]
  | cons a p ih =>
    obtain ⟨i, l, r⟩ := a
    rw [valid] at hp
    exact graft_low l r (ih hp.2.2)

theorem valid.split (hp : valid right y x p) (hq : valid right y x q)
    (ht : floorLabel t y ≤ 0) (hu : floorLabel u y ≤ 0) (he : plug p t = plug q u) :
    p = q ∧ t = u := by
  induction p generalizing q x with
  | nil =>
    rw [valid] at hp
    cases q with
    | nil => exact ⟨rfl, he⟩
    | cons b q =>
      obtain ⟨i, l, r⟩ := b
      rw [valid] at hq
      exact (hq.1.ne hp.symm).elim
  | cons a p ih =>
    obtain ⟨i, l, r⟩ := a
    rw [valid] at hp
    cases q with
    | nil =>
      rw [valid] at hq
      exact (hp.1.ne hq.symm).elim
    | cons b q =>
      obtain ⟨j, l', r'⟩ := b
      rw [valid] at hq
      rw [plug, plug] at he
      obtain ⟨rfl, rfl, he', rfl⟩ :=
        unique_side hp.2.1 hq.2.1 (hp.2.2.hit ht) (hq.2.2.hit hu) he
      obtain ⟨rfl, htu⟩ := ih hp.2.2 hq.2.2 he'
      exact ⟨rfl, htu⟩

theorem decompose (right : Bool) (hy : 0 ≤ y) (hx : y ≤ x) (ht : floorLabel t x ≤ 0) :
    ∃ p u, valid right y x p ∧ floorLabel u y ≤ 0 ∧ plug p u = t := by
  induction t using WellFounded.induction
      (measure (fun v : Forest => v.numNodes)).wf generalizing x with
  | h t ih =>
    rcases hx.eq_or_lt with rfl | hlt
    · exact ⟨[], t, rfl, ht, rfl⟩
    obtain ⟨l, i, v, r, hl, hv, he⟩ := select_child right t (hy.trans_lt hlt) ht
    have hlt' : v.numNodes < t.numNodes := by rw [← he, graft_size]; omega
    have hle : y ≤ offspring x i := by unfold offspring; omega
    obtain ⟨p, u, hp, hu, h⟩ := ih v hlt' hle hv
    exact ⟨(i, l, r) :: p, u, ⟨hlt, hl, hp⟩, hu, by rw [plug, h, he]⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
