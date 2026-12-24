import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAxisBoundSplit

/-! For fixed sum and excess, the balanced residual list minimizes the sum of squares. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound

open Universal

def squares (d : List ℤ) := (d.map fun i => i ^ 2).sum

theorem squares_append (d e : List ℤ) : squares (d ++ e) = squares d + squares e := by
  simp [squares]

theorem squares_perm {d e : List ℤ} (h : d.Perm e) : squares d = squares e :=
  (h.map _).sum_eq

theorem squares_le (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i) : squares d ≤ d.sum ^ 2 := by
  induction d with
  | nil => simp [squares]
  | cons i d ih =>
    have ht := fun j hj => hd j (List.mem_cons_of_mem i hj)
    have hi := hd i List.mem_cons_self
    have hn : 0 ≤ d.sum := List.sum_nonneg fun j hj => le_trans (by decide) (ht j hj)
    change i ^ 2 + squares d ≤ (i + d.sum) ^ 2
    nlinarith [ih ht]

private def loss (a : ℤ) (d : List ℤ) :=
  (d.map fun i => if i = 2 then 0 else (i - a) * (i - a - 1)).sum

private theorem loss_eq (a : ℤ) (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i) :
    loss a d = squares d - (2 * a + 1) * d.sum + d.length * a * (a + 1) -
      ((d.length : ℤ) - Slope.excess d) * (2 - a) * (1 - a) := by
  induction d with
  | nil => simp [loss,squares,Slope.excess]
  | cons i d ih =>
    have h := ih fun j hj => hd j (List.mem_cons_of_mem i hj)
    have hi := hd i List.mem_cons_self
    rw [show loss a (i :: d) = (if i = 2 then 0 else (i-a) * (i-a-1)) + loss a d from rfl,
      show squares (i :: d) = i ^ 2 + squares d from rfl,h,List.length_cons,List.sum_cons,
      Slope.excess_cons]
    by_cases he : i = 2
    · subst i
      norm_num
      ring
    rw [ite_eq_right he,ite_eq_left (show 3 ≤ i by omega)]
    push_cast
    ring

private theorem loss_nonneg (a : ℤ) (d : List ℤ) :
    0 ≤ loss a d ∧ (loss a d = 0 ↔ ∀ i ∈ d, band a i) := by
  induction d with
  | nil => simp [loss]
  | cons i d ih =>
    have h : 0 ≤ (i - a) * (i - a - 1) := by
      rcases le_or_gt i a with hi | hi
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact mul_nonneg (by omega) (by omega)
    have ht := ih.1
    rw [show loss a (i :: d) = (if i = 2 then 0 else (i-a) * (i-a-1)) + loss a d from rfl]
    by_cases he : i = 2
    · simp only [he,ite_true,zero_add,List.forall_mem_cons,ih.2]
      exact ⟨ht,fun h => ⟨Or.inl rfl,h⟩,fun h => h.2⟩
    rw [ite_eq_right he,List.forall_mem_cons,← ih.2]
    refine ⟨add_nonneg h ht,?_⟩
    have he' : (i - a) * (i - a - 1) = 0 ↔ band a i := by
      rw [mul_eq_zero,band]
      omega
    rw [← he']
    omega

theorem balanced_min {a : ℤ} (ha : 3 ≤ a) {d e : List ℤ} (hd : ∀ i ∈ d, band a i)
    (he : ∀ i ∈ e, 2 ≤ i) (hl : e.length = d.length)
    (hr : Slope.excess e = Slope.excess d) (hs : e.sum = d.sum) (hq : squares e ≤ squares d) :
    d.Perm e := by
  have hd' (i : ℤ) (hi : i ∈ d) : 2 ≤ i := by
    have h := hd i hi
    unfold band at h
    omega
  have hz := (loss_nonneg a d).2.mpr hd
  have ht := (loss_nonneg a e).1
  have he' : loss a e = 0 := by
    rw [loss_eq a d hd'] at hz
    rw [loss_eq a e he,hl,hr,hs] at ht ⊢
    omega
  have hb := (loss_nonneg a e).2.mp he'
  refine Slope.unique (x := a + 1) (by omega) ?_ ?_ hl hr hs
  · intro i hi
    have h := hd i hi
    unfold band at h
    omega
  intro i hi
  have h := hb i hi
  unfold band at h
  omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound
