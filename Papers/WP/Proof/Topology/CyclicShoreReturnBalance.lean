import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! In a cyclic collection of crossing arcs the two types of same-shore
returns balance, since a crossing switches the actual incoming shore. -/

set_option autoImplicit false

open scoped BigOperators

namespace WP.Topology

/-- Either no consecutive interval returns to the same shore, or some
interval returns on each of the two original signed shores. -/
theorem finite_cyclic_signed_shore_returns_balance
    {I : Type*} [Finite I] (next : Equiv.Perm I) (leaving : I → Bool)
    (i : I) (h : leaving i = !(leaving (next i))) :
    ∃ j, leaving j = !(leaving (next j)) ∧ leaving j ≠ leaving i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let sign (j : I) : ℤ := if leaving j then 1 else 0
  have hSum : (∑ j, sign (next j)) = ∑ j, sign j := Equiv.sum_comp next sign
  by_contra! hNone
  have hLe (j : I) : if leaving i then sign (next j) ≤ sign j else sign j ≤ sign (next j) := by
    have hNo : leaving j = !(leaving (next j)) → leaving j = leaving i := by
      intro hn
      exact hNone j hn
    generalize hS : leaving i = e at hNo ⊢
    generalize hJ : leaving j = u at hNo ⊢
    generalize hT : leaving (next j) = v at hNo ⊢
    unfold sign
    rw [hJ,hT]
    cases e <;> cases u <;> cases v <;> simp_all
  by_cases hi : leaving i
  · have hDrop : sign (next i) < sign i := by
      have hT : leaving (next i) = false := by
        cases hT : leaving (next i) <;> simp_all
      simp [sign,hi,hT]
    have hStrict := Finset.sum_lt_sum (fun j _ => by simpa only [hi,ite_true] using hLe j)
      ⟨i,Finset.mem_univ _,hDrop⟩
    exact (ne_of_lt hStrict) hSum
  · have hRise : sign i < sign (next i) := by
      have hi' : leaving i = false := Bool.eq_false_of_not_eq_true hi
      have hT : leaving (next i) = true := by
        cases hT : leaving (next i) <;> simp_all
      simp [sign,hi',hT]
    have hStrict := Finset.sum_lt_sum (fun j _ => by simpa [hi] using hLe j)
      ⟨i,Finset.mem_univ _,hRise⟩
    exact (ne_of_lt hStrict) hSum.symm

end WP.Topology
