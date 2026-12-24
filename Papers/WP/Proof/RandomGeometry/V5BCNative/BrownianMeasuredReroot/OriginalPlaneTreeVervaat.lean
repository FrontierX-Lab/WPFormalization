import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridge

/-! The finite Vervaat bijection keeps both the true ordered plane
shape and the original position of the cut. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open DyckStep

variable {m : ℕ}

/-- Complete an ordered Dyck contour by the required final downward step. -/
def completed (q : PlaneShape m) : OddBridge m := by
  have hLen : q.val.toList.length = 2 * m := by
    rw [← q.val.two_mul_semilength_eq_length, q.property]
  have hU : q.val.toList.count U = m := q.property
  have hD : q.val.toList.count D = m := q.val.count_U_eq_count_D.symm.trans hU
  exact ⟨q.val.toList ++ [D], by simp [hLen], by simp [hU], by simp [hD]⟩

theorem completed_injective : Function.Injective (completed (m := m)) := by
  intro q r h
  apply Subtype.ext
  apply DyckWord.ext
  exact List.append_cancel_right (congrArg Subtype.val h)

theorem completed_good (q : PlaneShape m) : (completed q).Good := by
  intro i
  have hi : i.val ≤ q.val.toList.length := by
    rw [← q.val.two_mul_semilength_eq_length, q.property]
    exact Nat.le_of_lt_succ i.isLt
  change ((q.val.toList ++ [D]).take i.val).count D ≤
    ((q.val.toList ++ [D]).take i.val).count U
  rw [List.take_append_of_le_length hi]
  exact q.val.count_D_le_count_U i.val

/-- Any bridge with nonnegative proper prefixes ends in a down step.
Removing that step gives the original ordered tree's Dyck word. -/
theorem exists_completed (w : OddBridge m) (h : w.Good) :
    ∃ q : PlaneShape m, completed q = w := by
  obtain ⟨hLen, hU, hD⟩ := w.property
  have hn : w.val ≠ [] := by
    intro he
    rw [he, List.length_nil] at hLen
    omega
  obtain ⟨p, d, hp⟩ : ∃ p d, w.val = p ++ [d] :=
    ⟨w.val.dropLast, w.val.getLast hn, (List.dropLast_append_getLast hn).symm⟩
  rw [hp, List.length_append, List.length_singleton] at hLen
  have hplen : p.length = 2 * m := Nat.succ.inj hLen
  have hgood (i : ℕ) (hi : i ≤ p.length) : (p.take i).count D ≤ (p.take i).count U := by
    have ht := h ⟨i, by omega⟩
    rw [hp, List.take_append_of_le_length hi] at ht
    exact ht
  have he := hgood p.length le_rfl
  rw [List.take_length] at he
  rw [hp] at hU hD
  cases d with
  | U =>
    simp at hU hD
    omega
  | D =>
    have hu : p.count U = m := by simpa using hU
    have hd : p.count D = m := by simpa using hD
    have heq := hu.trans hd.symm
    let q : DyckWord := ⟨p, heq, fun i => by
      rcases le_total i p.length with hi | hi
      · exact hgood i hi
      · rw [List.take_of_length_le hi]
        exact he⟩
    exact ⟨⟨q, hu⟩, Subtype.ext hp.symm⟩

/-- Undo the good rotation, restoring the original unrooted word with
its first proper-prefix minimum at the specified rank. -/
def uncut (x : PlaneShape m × Fin (2 * m + 1)) : OddBridge m :=
  (completed x.1).rotate (2 * m + 1 - x.2.val)

theorem uncut_rotate (q : PlaneShape m) (k : Fin (2 * m + 1)) :
    (uncut (q, k)).rotate k.val = completed q :=
  rotate_cancel' _ _

private theorem uncut_good (q : PlaneShape m) (k : Fin (2 * m + 1)) :
    (uncut (q, k)).rotate k.val |>.Good := by
  rw [uncut_rotate]
  exact completed_good q

theorem uncut_bijective : Function.Bijective (uncut (m := m)) := by
  constructor
  · rintro ⟨q, i⟩ ⟨r, j⟩ h
    have hj := uncut_good r j
    rw [← h] at hj
    have hij := (unique_good_rotation _).unique (uncut_good q i) hj
    subst j
    refine Prod.ext (completed_injective ?_) rfl
    exact (uncut_rotate q i).symm.trans
      ((congrArg (fun w => rotate w i.val) h).trans (uncut_rotate r i))
  · intro w
    obtain ⟨k, hk, _⟩ := unique_good_rotation w
    obtain ⟨q, hq⟩ := exists_completed _ hk
    exact ⟨(q, k), (congrArg (fun v => rotate v (2 * m + 1 - k.val)) hq).trans
      (rotate_cancel w k)⟩

/-- Record the ordered plane tree and the position where its traversal starts. -/
def vervaat (m : ℕ) : OddBridge m ≃ PlaneShape m × Fin (2 * m + 1) :=
  (Equiv.ofBijective uncut uncut_bijective).symm

theorem vervaat_uncut (q : PlaneShape m) (k : Fin (2 * m + 1)) :
    vervaat m (uncut (q, k)) = (q, k) :=
  (vervaat m).apply_symm_apply _

theorem vervaat_rotate (w : OddBridge m) :
    w.rotate (vervaat m w).2.val = completed (vervaat m w).1 := by
  obtain ⟨⟨q, k⟩, rfl⟩ := uncut_bijective.surjective w
  rw [vervaat_uncut]
  exact uncut_rotate q k

/-- Ties in the minimum are settled at its first occurrence. -/
theorem vervaat_minimum (w : OddBridge m) :
    (∀ j : Fin (2 * m + 1), w.height (vervaat m w).2.val ≤ w.height j.val) ∧
      ∀ j : Fin (2 * m + 1), j < (vervaat m w).2 →
        w.height (vervaat m w).2.val < w.height j.val := by
  apply good_rotation_minimum
  rw [vervaat_rotate]
  exact completed_good _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
