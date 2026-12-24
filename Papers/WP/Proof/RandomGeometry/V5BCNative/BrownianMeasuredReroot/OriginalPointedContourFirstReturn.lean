import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-! First-return permutations restrict the original cyclic orders to
a specified subset of actual incidences. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

section FirstReturn

universe w
variable {D : Type w} [Finite D] (R : Equiv.Perm D) (P : D → Prop) [DecidablePred P]

omit [DecidablePred P] in
private theorem return_exists (d : Subtype P) : ∃ k, 0 < k ∧ P ((R^k) d.val) := by
  refine ⟨orderOf R,orderOf_pos R,?_⟩
  rw [pow_orderOf_eq_one,Equiv.Perm.one_apply]
  exact d.property

private def returnLength (d : Subtype P) : ℕ := Nat.find (return_exists R P d)

private theorem returnLength_pos (d : Subtype P) : 0 < returnLength R P d :=
  (Nat.find_spec (return_exists R P d)).1

private def returnStep (d : Subtype P) : Subtype P :=
  ⟨(R ^ returnLength R P d) d.val,(Nat.find_spec (return_exists R P d)).2⟩

private theorem returnStep_injective : Function.Injective (returnStep R P) := by
  have hOrdered (a b : Subtype P) (h : returnStep R P a = returnStep R P b)
      (hle : returnLength R P a ≤ returnLength R P b) : a = b := by
    let k := returnLength R P a
    let l := returnLength R P b
    have hVal : (R^k) a.val = (R^l) b.val := congrArg Subtype.val h
    have hk : k + (l-k) = l := by omega
    have hSplit : (R ^ (l-k)) b.val = a.val := by
      apply (R^k).injective
      rw [←Equiv.Perm.mul_apply,←pow_add,hk]
      exact hVal.symm
    have hMin (hNe : k < l) : l ≤ l-k := Nat.find_min' (return_exists R P b)
      ⟨by omega,hSplit.symm ▸ a.property⟩
    have hkPos : 0 < k := returnLength_pos R P a
    have hEq : k = l := by
      by_contra hn
      have := hMin (lt_of_le_of_ne hle hn)
      omega
    rw [hEq] at hVal
    exact Subtype.ext ((R^l).injective hVal)
  intro a b h
  rcases le_total (returnLength R P a) (returnLength R P b) with hle | hle
  · exact hOrdered a b h hle
  · exact (hOrdered b a h.symm hle).symm

/-- The permutation of a subset induced by its first positive return
under the original finite permutation. -/
def firstReturnPerm : Equiv.Perm (Subtype P) :=
  Equiv.ofBijective (returnStep R P)
    ⟨returnStep_injective R P,Finite.surjective_of_injective (returnStep_injective R P)⟩

theorem firstReturnPerm_eq_of_first (d e : Subtype P) (k : ℕ)
    (hk : 0 < k) (hLast : (R^k) d.val = e.val)
    (hEarlier : ∀ j, 0 < j → j < k → ¬ P ((R^j) d.val)) :
    firstReturnPerm R P d = e := by
  have hUpper : returnLength R P d ≤ k :=
    Nat.find_min' (return_exists R P d) ⟨hk,hLast.symm ▸ e.property⟩
  have hEq : returnLength R P d = k := by
    rcases lt_or_eq_of_le hUpper with h | h
    · exact (hEarlier _ (returnLength_pos R P d) h
        (Nat.find_spec (return_exists R P d)).2).elim
    · exact h
  apply Subtype.ext
  change (R ^ returnLength R P d) d.val = e.val
  rwa [hEq]

theorem firstReturnPerm_exists_first (d : Subtype P) :
    ∃ k : ℕ, 0 < k ∧ (R^k) d.val = (firstReturnPerm R P d).val ∧
      ∀ j, 0 < j → j < k → ¬ P ((R^j) d.val) := by
  refine ⟨returnLength R P d,returnLength_pos R P d,rfl,?_⟩
  intro j hj hj' hP
  exact (Nat.not_lt_of_ge (Nat.find_min' (return_exists R P d) ⟨hj,hP⟩)) hj'

/-- Reversing a finite permutation reverses the exact first-return
order on the same subset. -/
theorem firstReturnPerm_symm :
    firstReturnPerm R.symm P = (firstReturnPerm R P).symm := by
  apply Equiv.ext
  intro e
  let d := (firstReturnPerm R P).symm e
  obtain ⟨k,hk,hHit,hEarlier⟩ := firstReturnPerm_exists_first R P d
  rw [(firstReturnPerm R P).apply_symm_apply e] at hHit
  have hBack (j : ℕ) (hj : j ≤ k) :
      (R.symm^j) e.val = (R^(k-j)) d.val := by
    apply (R^j).injective
    rw [←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,←pow_add]
    have hIndex : j + (k-j) = k := by omega
    have hCancel : R^j * R.symm^j = 1 := by
      change R^j * (R⁻¹)^j = 1
      rw [inv_pow,mul_inv_cancel]
    rwa [hIndex,hCancel,Equiv.Perm.one_apply,eq_comm]
  apply firstReturnPerm_eq_of_first R.symm P e d k hk
  · rw [hBack k le_rfl,Nat.sub_self,pow_zero,Equiv.Perm.one_apply]
  · intro j hj hj'
    rw [hBack j hj'.le]
    exact hEarlier (k-j) (by omega) (by omega)

theorem firstReturn_sameCycle_iff (a b : Subtype P) :
    (firstReturnPerm R P).SameCycle a b ↔ R.SameCycle a.val b.val := by
  let T := firstReturnPerm R P
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    change (T^k) a = b at hk
    rw [←hk]
    clear h hk b
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      refine ih.trans ?_
      exact ⟨(returnLength R P ((T^k) a) : ℤ),by simp only [zpow_natCast]; rfl⟩
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    have hAux (k : ℕ) (a : Subtype P) (hk : (R^k) a.val = b.val) :
        ∃ j : ℕ, (T^j) a = b := by
      induction k using Nat.strong_induction_on generalizing a with
      | h k ih =>
        by_cases hz : k = 0
        · subst k
          exact ⟨0,Subtype.ext hk⟩
        · let L := returnLength R P a
          have hLe : L ≤ k :=
            Nat.find_min' (return_exists R P a) ⟨Nat.pos_of_ne_zero hz,hk.symm ▸ b.property⟩
          have hPos : 0 < L := returnLength_pos R P a
          have hPart : (R ^ (k-L)) (T a).val = b.val := by
            change (R ^ (k-L)) ((R^L) a.val) = b.val
            rwa [←Equiv.Perm.mul_apply,←pow_add,Nat.sub_add_cancel hLe]
          obtain ⟨j,hj⟩ := ih (k-L) (by omega) (T a) hPart
          exact ⟨j+1,by simpa only [pow_succ,Equiv.Perm.mul_apply] using hj⟩
    obtain ⟨j,hj⟩ := hAux k a hk
    exact ⟨(j : ℤ),by simpa only [zpow_natCast,T] using hj⟩

end FirstReturn

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
