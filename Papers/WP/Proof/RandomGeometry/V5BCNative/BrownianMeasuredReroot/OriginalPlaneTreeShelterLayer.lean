import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShelterFamily

/-! A thin annulus at the innermost stop. Its exact bound ensures the
retained subtree descends beyond both neighbouring mesh levels. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def fringe (y : ℤ) (s : ℕ) (t : Forest) : Prop :=
  hit y t ∧ -(2 * (s : ℤ)) < floorLabel t y

def deep (right : Bool) (y : ℤ) (s : ℕ) (x : ℤ) (u : Forest) : Prop :=
  ∀ p t, valid right y x p → hit y t → plug p t = u → floorLabel t y ≤ -(2 * (s : ℤ))

variable {x y z : ℤ} {s : ℕ} {right : Bool} {t u : Forest} {p : Frames}

theorem fringe_formula (y : ℤ) (s : ℕ) :
    amount (fringe y s) + hitMass (y + 2 * s) = hitMass y := by
  rw [← amount_hit_zero, ← amount_hit_zero, amount_disjoint]
  · apply congrArg amount
    ext t
    unfold fringe hit
    rw [floor_shift]
    omega
  intro t h hu
  unfold hit at hu
  rw [floor_shift] at hu
  exact h.2.not_ge (by omega)

private theorem ratio_inequality {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    4 / ((a + 1) * (a + 2)) - 4 / ((a + b + 1) * (a + b + 2)) ≤
      2 * b / a * (4 / ((a + 1) * (a + 2))) := by
  field_simp
  linarith only [mul_nonneg hb (show 0 ≤ 3 * a + 4 + 3 * a * b + 6 * b + 2 * b ^ 2 by
    positivity)]

theorem fringe_bound (hy : 0 < y) (s : ℕ) :
    amount (fringe y s) ≤ 4 * s / (y : ℝ) * hitMass y := by
  have he := fringe_formula y s
  rw [eq_sub_iff_add_eq.mpr he, hit_formula hy.le, hit_formula (by positivity)]
  push_cast
  rw [show 4 * (s : ℝ) = 2 * (2 * (s : ℝ)) by ring]
  exact ratio_inequality (by positivity) (by positivity)

theorem deep.next (h : deep right y s x u) (hp : valid right z x p) (he : plug p t = u) :
    deep right y s z t := by
  intro q v hq hv hv'
  exact h (p ++ q) v (hp.append hq) hv (by rw [plug_append, hv', he])

theorem valid.floor (hp : valid right y x p) (t : Forest) :
    floorLabel (plug p t) x ≤ floorLabel t y := by
  induction p generalizing x with
  | nil => rw [valid] at hp; rw [plug, hp]
  | cons a p ih =>
    obtain ⟨i, l, r⟩ := a
    rw [valid] at hp
    rw [plug, graft_floor]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (ih hp.2.2))

theorem deep.floor (h : deep right y s x u) (hy : 0 ≤ y) (hx : y ≤ x) (hu : hit x u) :
    floorLabel u x ≤ -(2 * (s : ℤ)) := by
  obtain ⟨q, v, hq, hv, he⟩ := decompose right hy hx hu
  exact (congrArg (fun t => floorLabel t x) he.symm).trans_le
    ((hq.floor v).trans (h q v hq hv he))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
