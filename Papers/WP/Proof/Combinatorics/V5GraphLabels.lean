import Papers.WP.Proof.Statements.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphLabels
open scoped BigOperators

theorem dimension_int (g n : ℕ) (hs : Stable g n) :
    (dimension g n : ℤ) = 3*(g : ℤ)+(n : ℤ)-3 := by
  have hdim : 3 ≤ 3*g+n := by unfold Stable at hs; omega
  simp only [dimension,Nat.cast_sub hdim,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem dimension_sum_int {b : ℕ} (a p m : Fin b → ℕ)
    (hs : ∀ i, Stable (a i) (p i+m i)) :
    (∑ i, (dimension (a i) (p i+m i) : ℤ)) =
      3*(∑ i, (a i : ℤ))+(∑ i, (p i : ℤ))+(∑ i, (m i : ℤ))-3*(b : ℤ) := by
  simp_rw [dimension_int _ _ (hs _),Nat.cast_add]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The precise source Euler and slot equations give minus the number of
ACTUAL edges. The c=2 Euler correction is retained; no graph-weight formula
or coefficient result is assumed. -/
theorem graph_dimension_balance (g n k sigma b c : ℕ)
    (outsideGenus outsideSlots outsideCusps : Fin b → ℕ)
    (carrierGenus carrierCusps carrierSlots : Fin c → ℕ)
    (hParent : Stable g n)
    (hOutside : ∀ i, Stable (outsideGenus i) (outsideSlots i+outsideCusps i))
    (hCarrier : ∀ i, Stable (carrierGenus i) (carrierCusps i+carrierSlots i))
    (hEuler : (∑ i, (outsideGenus i : ℤ))+(∑ i, (carrierGenus i : ℤ))+
      (k : ℤ)-(sigma : ℤ)+1=(g : ℤ)+(b : ℤ)+(c : ℤ))
    (hSlots : (∑ i, (outsideSlots i : ℤ))=(k : ℤ)-2*(sigma : ℤ))
    (hCarrierSlots : (∑ i, (carrierSlots i : ℤ))=(k : ℤ))
    (hCusps : (∑ i, (outsideCusps i : ℤ))+(∑ i, (carrierCusps i : ℤ))=(n : ℤ)) :
    (∑ i, (dimension (outsideGenus i) (outsideSlots i+outsideCusps i) : ℤ))+
      (∑ i, (dimension (carrierGenus i) (carrierCusps i+carrierSlots i) : ℤ))-
      (dimension g n : ℤ)=(sigma : ℤ)-(k : ℤ) := by
  rw [dimension_sum_int _ _ _ hOutside,dimension_sum_int _ _ _ hCarrier,dimension_int _ _ hParent]
  omega

end WP.V5.Stage1.GraphLabels
