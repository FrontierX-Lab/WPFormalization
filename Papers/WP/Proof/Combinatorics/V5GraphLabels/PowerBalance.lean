import Papers.WP.Proof.Combinatorics.V5GraphLabels
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphLabels
open scoped BigOperators

/-- The real power identity forced by the signed dimension balance. -/
theorem component_power_balance (x : ℝ) (hx : x ≠ 0) {b c : ℕ}
    (dOutside : Fin b → ℕ) (dCarrier : Fin c → ℕ) (dParent : ℕ) (e : ℤ)
    (he : (∑ i, (dOutside i : ℤ))+(∑ i, (dCarrier i : ℤ))-(dParent : ℤ)=e) :
    (∏ i, x^(dOutside i))*(∏ i, x^(dCarrier i))=x^dParent*x^e := by
  rw [Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,← pow_add]
  have hsum : (((∑ i, dOutside i)+(∑ i, dCarrier i) : ℕ) : ℤ) = (dParent : ℤ)+e := by
    push_cast
    omega
  calc
    _ = x^((((∑ i, dOutside i)+(∑ i, dCarrier i) : ℕ) : ℤ)) := (zpow_natCast _ _).symm
    _ = x^((dParent : ℤ)+e) := by rw [hsum]
    _ = _ := by rw [zpow_add₀ hx,zpow_natCast]

end WP.V5.Stage1.GraphLabels
