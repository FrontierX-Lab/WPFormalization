import Papers.WP.Proof.Geometry.CircularContactAdjacency

noncomputable section
open Set Real
open WP.Geometry.CircularSectors

namespace WP.Geometry.PlanarRays

/-- Quotient sectors up to width π have the same exact principal circular interval.
Unlike a cone equivalence, this also includes the antipodal closed semicircle. -/
theorem weakSector_iff_principal_of_arg_pos (a b x : ℂ) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : x ≠ 0) (harg : 0 < (b / a).arg) :
    x ∈ properCircularSector a b ↔ x ∈ principalCircularInterval a b := by
  have hblo := harg
  have hbhi := Complex.arg_le_pi (b / a)
  have haL := Complex.neg_pi_lt_arg a
  have haH := Complex.arg_le_pi a
  have hbL := Complex.neg_pi_lt_arg b
  have hbH := Complex.arg_le_pi b
  have hxL := Complex.neg_pi_lt_arg x
  have hxH := Complex.arg_le_pi x
  rw [arg_div_principal_cut b a hb ha] at hblo hbhi
  change (0 ≤ (x / a).arg ∧ (x / a).arg ≤ (b / a).arg) ↔ _
  rw [arg_div_principal_cut x a hx ha, arg_div_principal_cut b a hb ha]
  change _ ↔ (if a.arg ≤ b.arg then a.arg ≤ x.arg ∧ x.arg ≤ b.arg
    else a.arg ≤ x.arg ∨ x.arg ≤ b.arg)
  split_ifs at hblo hbhi ⊢ <;> grind

/-- The closed reverse circular interval contains every key except those strictly inside
its forward complement; endpoints are retained on both arcs. -/
theorem reverse_interval_of_forward_exclusion (a b x : ℂ) (hab : a.arg ≠ b.arg)
    (hgap : x ∈ principalCircularInterval a b → x.arg = a.arg ∨ x.arg = b.arg) :
    x ∈ principalCircularInterval b a := by
  unfold principalCircularInterval at *
  simp only [mem_ofPred_eq] at *
  split_ifs at hgap ⊢ <;> grind

/-- Consecutive finite ordered keys have no additional key in their closed cyclic interval,
including the last/first branch through the principal cut. -/
theorem next_circular_interval_endpoints {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℝ)
    (hk : StrictMono k) (i r : Fin n)
    (hr : if k i ≤ k (finRotate n i) then k i ≤ k r ∧ k r ≤ k (finRotate n i)
      else k i ≤ k r ∨ k r ≤ k (finRotate n i)) : r = i ∨ r = finRotate n i := by
  let : NeZero n := ⟨by omega⟩
  let j := finRotate n i
  have hj : j.val = (i.val + 1) % n := by
    dsimp only [j]
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  change (if k i ≤ k j then k i ≤ k r ∧ k r ≤ k j else k i ≤ k r ∨ k r ≤ k j) at hr
  simp only [hk.le_iff_le] at hr
  by_cases hlast : i.val + 1 = n
  · have hjzero : j.val = 0 := by rw [hlast, Nat.mod_self] at hj; exact hj
    have hji : j < i := by change j.val < i.val; omega
    rw [ite_eq_right (not_le.mpr hji)] at hr
    rcases hr with hi | hjr
    · left
      apply Fin.ext
      change i.val ≤ r.val at hi
      have := r.isLt
      omega
    · right
      apply Fin.ext
      change r.val ≤ j.val at hjr
      omega
  · have hi : i.val + 1 < n := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt hi] at hj
    have hij : i < j := by change i.val < j.val; omega
    rw [ite_eq_left hij.le] at hr
    have hri : i.val ≤ r.val := hr.1
    have hrj : r.val ≤ j.val := hr.2
    have heq : r.val = i.val ∨ r.val = j.val := by omega
    exact heq.imp Fin.ext Fin.ext

theorem arg_div_pos_of_im_nonneg (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.arg ≠ b.arg) (him : 0 ≤ (a / b).im) : 0 < (a / b).arg := by
  have hp := Complex.arg_nonneg_iff.mpr him
  apply lt_of_le_of_ne hp
  intro hz
  have hray := Complex.sameRay_iff_arg_div_eq_zero.mpr hz.symm
  rcases Complex.sameRay_iff.mp hray with h | h | h
  exacts [(ha h).elim, (hb h).elim, (hab h).elim]

end WP.Geometry.PlanarRays
