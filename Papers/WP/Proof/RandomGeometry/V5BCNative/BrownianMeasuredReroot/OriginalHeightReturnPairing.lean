import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic

/-! A finite depth contour determines the literal opposite visits
when each upward edge closes at its first return to the same height. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

variable {n : ℕ} (height : ℕ → ℕ)

private def IsHeightReturn (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, i < p i → height ((p i).val + 1) = height i.val ∧
    ∀ k, i.val < k → k ≤ (p i).val → height i.val < height k

private theorem returnPair_up {p : Equiv.Perm (Fin n)}
    (hReturn : IsHeightReturn height p) {i : Fin n} (h : i < p i) :
    height i.val < height (i.val+1) :=
  (hReturn i h).2 (i.val+1) (Nat.lt_succ_self i.val) h

private theorem returnPair_down {p : Equiv.Perm (Fin n)}
    (hInv : Function.Involutive p) (hReturn : IsHeightReturn height p) {i : Fin n} (h : p i < i) :
    height (i.val+1) < height i.val := by
  have hEarlier : p i < p (p i) := by rwa [hInv i]
  have hs := hReturn (p i) hEarlier
  rw [hInv i] at hs
  rw [hs.1]
  exact hs.2 i.val h le_rfl

/-- The exact first-height-return condition determines a fixed-point
free opposite-visit pairing on the original finite indices. -/
theorem oppositePairing_eq_of_firstHeightReturn (p q : Equiv.Perm (Fin n))
    (hp : Function.Involutive p) (hq : Function.Involutive q)
    (hpNe : ∀ i, p i ≠ i) (hqNe : ∀ i, q i ≠ i)
    (hpReturn : ∀ i : Fin n, i < p i → height ((p i).val + 1) = height i.val ∧
      ∀ k, i.val < k → k ≤ (p i).val → height i.val < height k)
    (hqReturn : ∀ i : Fin n, i < q i → height ((q i).val + 1) = height i.val ∧
      ∀ k, i.val < k → k ≤ (q i).val → height i.val < height k) : p = q := by
  have hEarlier (i : Fin n) (hi : i < p i) : p i = q i := by
    have hUp := returnPair_up height hpReturn hi
    have hQ : i < q i := (lt_or_gt_of_ne (hqNe i).symm).resolve_right (fun h =>
      (not_lt_of_ge (returnPair_down height hq hqReturn h).le) hUp)
    rcases lt_trichotomy (p i) (q i) with hlt | heq | hgt
    · have hLower := (hqReturn i hQ).2 ((p i).val+1) (by omega) hlt
      rw [(hpReturn i hi).1] at hLower
      exact (lt_irrefl _ hLower).elim
    · exact heq
    · have hLower := (hpReturn i hi).2 ((q i).val+1) (by omega) hgt
      rw [(hqReturn i hQ).1] at hLower
      exact (lt_irrefl _ hLower).elim
  apply Equiv.ext
  intro i
  rcases lt_or_gt_of_ne (hpNe i).symm with hi | hi
  · exact hEarlier i hi
  · have h := hEarlier (p i) (by rwa [hp i])
    rw [hp i] at h
    exact (hq (p i)).symm.trans (congrArg q h).symm

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
