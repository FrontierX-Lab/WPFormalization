import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstVisitTime
import Mathlib.Data.Nat.Find

/-! The vertex rank is realized at the exact first prefix of the
original contour that contains that many up visits. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

private theorem countUp_prefix_succ (w : DyckWord) (i : ℕ) (h : i < w.toList.length) :
    (w.toList.take (i+1)).count U = (w.toList.take i).count U +
      if w.toList[i] = U then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h,List.count_append]
  cases w.toList[i] <;> simp

private theorem firstVisitIndex_exists (w : DyckWord) (k : Fin (w.semilength+1)) :
    ∃ i, i ≤ w.toList.length ∧ k.val ≤ (w.toList.take i).count U := by
  refine ⟨w.toList.length,le_rfl,?_⟩
  rw [List.take_length]
  exact Nat.le_of_lt_succ k.isLt

/-- The first contour time with the given number of upward visits. -/
def planeDyck_firstVisitIndex (w : DyckWord) (k : Fin (w.semilength+1)) : ℕ :=
  Nat.find (firstVisitIndex_exists w k)

theorem planeDyck_firstVisitIndex_le_length (w : DyckWord) (k : Fin (w.semilength+1)) :
    planeDyck_firstVisitIndex w k ≤ w.toList.length :=
  (Nat.find_spec (firstVisitIndex_exists w k)).1

@[simp] theorem planeDyck_firstVisitIndex_zero (w : DyckWord) :
    planeDyck_firstVisitIndex w 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.find_min' (firstVisitIndex_exists w 0) ⟨Nat.zero_le _, by simp⟩

theorem planeDyck_firstVisitIndex_count (w : DyckWord) (k : Fin (w.semilength+1)) :
    (w.toList.take (planeDyck_firstVisitIndex w k)).count U = k.val := by
  let i := planeDyck_firstVisitIndex w k
  have hi : i ≤ w.toList.length ∧ k.val ≤ (w.toList.take i).count U :=
    Nat.find_spec (firstVisitIndex_exists w k)
  by_cases hz : i = 0
  · change (w.toList.take i).count U = k.val
    rw [hz,List.take_zero,List.count_nil] at hi ⊢
    exact (Nat.eq_zero_of_le_zero hi.2).symm
  · let j := i-1
    have hji : j < i := by omega
    have hj : j < w.toList.length := lt_of_lt_of_le hji hi.1
    have hMin := Nat.find_min (firstVisitIndex_exists w k) hji
    have hPrev : (w.toList.take j).count U < k.val := by
      by_contra hn
      exact hMin ⟨hj.le,le_of_not_gt hn⟩
    have hCount := countUp_prefix_succ w j hj
    rw [show j+1=i by omega] at hCount
    have hLe : (w.toList.take i).count U ≤ (w.toList.take j).count U + 1 := by
      rw [hCount]
      split <;> omega
    change (w.toList.take i).count U = k.val
    omega

/-- A first visit to a nonroot finite vertex is an actual upward
traversal immediately before its first contour time. -/
theorem planeDyck_firstVisitIndex_preceding_up (w : DyckWord) (k : Fin (w.semilength+1))
    (hk : 0 < k.val) :
    ∃ j : Fin w.toList.length, j.val+1 = planeDyck_firstVisitIndex w k ∧
      w.toList.get j = U := by
  let i := planeDyck_firstVisitIndex w k
  have hCount : (w.toList.take i).count U = k.val := planeDyck_firstVisitIndex_count w k
  have hi : 0 < i := by
    by_contra hn
    have hz : i = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz,List.take_zero,List.count_nil] at hCount
    omega
  have hBound : i ≤ w.toList.length := planeDyck_firstVisitIndex_le_length w k
  let j : Fin w.toList.length := ⟨i-1,by omega⟩
  have hji : j.val+1 = i := by change i-1+1=i; omega
  have hBefore : (w.toList.take j.val).count U < k.val := by
    by_contra hn
    have h := Nat.find_min (firstVisitIndex_exists w k) (show j.val < i by omega)
    exact h ⟨j.isLt.le,le_of_not_gt hn⟩
  have h := countUp_prefix_succ w j.val j.isLt
  rw [hji,hCount] at h
  refine ⟨j,hji,?_⟩
  by_contra hn
  have hNo : w.toList[j.val] ≠ U := by simpa only [List.get_eq_getElem] using hn
  rw [ite_eq_right hNo] at h
  omega

/-- Distinct actual vertex ranks give distinct successive first-visit
times in the finite original contour. -/
theorem planeDyck_firstVisitIndex_strictMono (w : DyckWord) :
    StrictMono (planeDyck_firstVisitIndex w) := by
  intro a b hab
  have hb := (Nat.find_spec (firstVisitIndex_exists w b)).2
  have hab' : a.val ≤ b.val := Nat.le_of_lt (show a.val < b.val from hab)
  have hLe := Nat.find_min' (firstVisitIndex_exists w a)
    ⟨planeDyck_firstVisitIndex_le_length w b,hab'.trans hb⟩
  refine lt_of_le_of_ne hLe ?_
  intro he
  have hA := planeDyck_firstVisitIndex_count w a
  rw [he,planeDyck_firstVisitIndex_count] at hA
  exact (ne_of_lt hab) (Fin.ext hA.symm)

/-- The genuine first-visit time differs from its uniform vertex
rank by no more than the height and one-vertex normalization terms. -/
theorem planeDyck_firstVisitIndex_timeError (w : DyckWord) (hN : 0 < w.semilength)
    (k : Fin (w.semilength+1)) :
    let i := planeDyck_firstVisitIndex w k
    |(i : ℝ) / (2 * w.semilength) - (k.val : ℝ) / (w.semilength + 1)| ≤
      (planeDyckPrefixHeight w i : ℝ) / (2 * w.semilength) + 1 / (w.semilength + 1) :=
  planeDyck_firstVisit_timeError w _ k.val
    (planeDyck_firstVisitIndex_le_length w k) (planeDyck_firstVisitIndex_count w k)
    (Nat.le_of_lt_succ k.isLt) hN

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
