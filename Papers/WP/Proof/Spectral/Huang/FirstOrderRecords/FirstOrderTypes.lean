import Papers.WP.Proof.Spectral.Huang.RawUpper.RawTailDomainDefinitions
import Papers.WP.Proof.Spectral.Huang.Records.RecordBudgets
import Mathlib.Tactic

namespace WP.V5.Spectral.FirstOrderRecordsProof
/-- Exactly the four intrinsic topologies of Euler complexity one; no support
cutoff, ambient genus/cusp restriction, or pointwise volume hypothesis occurs. -/
theorem complexity_one_types (h a k:ℕ)(hk:1 ≤ k)(hst:3 ≤ 2*h+a+k) :
    carrierComplexity h a k=1 ↔
      (h=0 ∧ a=0 ∧ k=3) ∨ (h=0 ∧ a=1 ∧ k=2) ∨
      (h=0 ∧ a=2 ∧ k=1) ∨ (h=1 ∧ a=0 ∧ k=1) := by
  unfold carrierComplexity
  omega

/-- The only possible quadratic cusp-label carrier is the two-cusp pants. -/
theorem complexity_one_quadratic_type (h a k:ℕ)(hk:1 ≤ k)(hst:3 ≤ 2*h+a+k)
    (hm:carrierComplexity h a k=1) :
    a ≤ 2 ∧ (2 ≤ a ↔ h=0 ∧ a=2 ∧ k=1) := by
  have ht := (complexity_one_types h a k hk hst).mp hm
  omega

end WP.V5.Spectral.FirstOrderRecordsProof
