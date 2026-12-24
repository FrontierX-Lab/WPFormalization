import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeRay

/-! Uniqueness of the distribution supported on two and two consecutive upper degrees. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope

open Universal

def Balanced (x : ℤ) (d : List ℤ) : Prop :=
  ∀ i ∈ d, 2 ≤ i ∧ i ≤ x ∧ (3 ≤ i → x ≤ i + 1)

variable {d e : List ℤ} {x : ℤ}

private theorem count_two (hd : ∀ i ∈ d, 2 ≤ i) : d.count 2 + excess d = d.length := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    have ht := ih fun j hj => hd j (List.mem_cons_of_mem i hj)
    have := hd i List.mem_cons_self
    simp only [List.count_cons,beq_iff_eq,excess_cons,List.length_cons]
    split_ifs <;> omega

private theorem counts (hx : 4 ≤ x) (hd : Balanced x d) :
    d.count x + d.count (x-1) = excess d := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    have ht := ih fun j hj => hd j (List.mem_cons_of_mem i hj)
    have := hd i List.mem_cons_self
    simp only [List.count_cons,beq_iff_eq,excess_cons]
    split_ifs <;> omega

theorem total (hx : 3 ≤ x) (hd : Balanced x d) :
    d.sum = 2 * (d.length : ℤ) + (x-3) * excess d + d.count x := by
  induction d with
  | nil => simp [excess]
  | cons i d ih =>
    have ht := ih fun j hj => hd j (List.mem_cons_of_mem i hj)
    have := hd i List.mem_cons_self
    simp only [List.count_cons,beq_iff_eq,excess_cons,List.length_cons,List.sum_cons,
      Nat.cast_add,Nat.cast_one,mul_add]
    split_ifs <;> simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] <;> omega

private theorem bound (hd : ∀ i ∈ d, 2 ≤ i ∧ i < x) :
    d.sum ≤ 2 * (d.length : ℤ) + (x-3) * excess d := by
  induction d with
  | nil => simp [excess]
  | cons i d ih =>
    have ht := ih fun j hj => hd j (List.mem_cons_of_mem i hj)
    have := hd i List.mem_cons_self
    simp only [excess_cons,List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,mul_add]
    split_ifs <;> simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] <;> omega

theorem find (hx : 3 ≤ x) (hd : Balanced x d) (hm : x ∈ d)
    (he : ∀ i ∈ e, 2 ≤ i) (hl : e.length = d.length)
    (hr : excess e = excess d) (hs : e.sum = d.sum) : ∃ i ∈ e, x ≤ i := by
  by_contra! h
  have hh := bound (d := e) (x := x) fun i hi => ⟨he i hi,h i hi⟩
  rw [hl,hr,hs,total hx hd] at hh
  have hp : 0 < d.count x := List.count_pos_iff.mpr hm
  omega

theorem unique (hx : 3 ≤ x) (hd : Balanced x d) (he : Balanced x e)
    (hl : e.length = d.length) (hr : excess e = excess d) (hs : e.sum = d.sum) : d.Perm e := by
  have ha := total hx hd
  rw [total hx he,hl,hr] at hs
  have hb : d.count x = e.count x := by omega
  have hc := count_two (d := d) fun i hi => (hd i hi).1
  have hf := count_two (d := e) fun i hi => (he i hi).1
  apply List.perm_iff_count.mpr
  intro i
  by_cases hi : i = 2
  · rw [hi]; omega
  by_cases hj : i = x
  · rw [hj,hb]
  by_cases hk : i = x-1
  · have ht := counts (by omega : 4 ≤ x) hd
    have hu := counts (by omega : 4 ≤ x) he
    rw [hk]
    omega
  have hn (L : List ℤ) (h : Balanced x L) : i ∉ L := by
    intro hy
    have := h i hy
    omega
  rw [List.count_eq_zero.mpr (hn d hd),List.count_eq_zero.mpr (hn e he)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope
