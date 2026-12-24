import Papers.WP.Proof.Coefficients.V5GraphArithmetic.Proof
import Mathlib

/-! Exactly the algebraic subclaims isolated in Task1. These statements concern
numbers satisfying the source genus and slot equations. They do not provide an
actual carrier, integration formula, graph weight or WP asymptotic. -/
set_option autoImplicit false
noncomputable section
namespace WP.Task2.CoefficientsWindows

-- Proposed ID: v5:claim:carrier-fixed-genus-exponent-identity.
theorem carrier_coefficient_exponent_identity (g h₀ k σ u v w c : ℕ)
    (hg : 1≤g) (hc : c=1 ∨ c=2) (l p : Fin w → ℕ)
    (hgenus : (∑ i, (l i : ℝ))=(g : ℝ)-h₀-k+σ+u+v+w+c-1)
    (hslots : (∑ i, (p i : ℝ))=(k : ℝ)-2*σ-u-2*v)
    (hstable : ∀ i, 1≤2*l i+p i-2) :
    (c : ℝ)-1+stableCoefficientExponent g 1-
      (∑ i, stableCoefficientExponent (l i) (p i)) =
        (5*(h₀ : ℝ)+3*((k : ℝ)-u-c)-σ-v)/2 := by
  exact WP.V5.CoefficientsVolume.GraphArithmetic.carrier_coefficient_exponent_identity_proof g h₀ k σ u v w c hg hc l p hgenus hslots hstable

/-- The simple-cut companion identity in the same U2 calculation. -/
theorem simple_coefficient_exponent_identity (g q u v w : ℕ)
    (hg : 1≤g) (hq : q=1 ∨ q=2) (l p : Fin w → ℕ)
    (hgenus : (∑ i, (l i : ℝ))=(g : ℝ)-q+u+v+w-1)
    (hslots : (∑ i, (p i : ℝ))=2*(q : ℝ)-u-2*v)
    (hstable : ∀ i, 1≤2*l i+p i-2) :
    (∑ i, stableCoefficientExponent (l i) (p i))-
      stableCoefficientExponent g 1+1 =
        (q : ℝ)-(3*(q : ℝ)-3*u-v)/2 := by
  exact WP.V5.CoefficientsVolume.GraphArithmetic.simple_coefficient_exponent_identity_proof g q u v w hg hq l p hgenus hslots hstable

-- Proposed ID: v5:eq:positive-stable-complexity.
/-- The exact H identity plus an explicit sufficient large-genus threshold.
No new paper estimate is assumed: hgenus and hslots are just the normal Euler
and slot-count constraints in the definition of a gluing graph. -/
theorem stable_exterior_complexity (g h₀ k σ u v w c : ℕ)
    (hc : c=1 ∨ c=2) (l p : Fin w → ℕ)
    (hgenus : (∑ i, (l i : ℝ))=(g : ℝ)-h₀-k+σ+u+v+w+c-1)
    (hslots : (∑ i, (p i : ℝ))=(k : ℝ)-2*σ-u-2*v)
    (hstable : ∀ i, 1≤2*l i+p i-2) :
    (∑ i, (2*(l i : ℝ)-2+p i))=2*(g : ℝ)-2*h₀-k+2*c-2+u ∧
    (h₀+k+1≤g → 1≤w) := by
  exact WP.V5.CoefficientsVolume.GraphArithmetic.stable_exterior_complexity_proof g h₀ k σ u v w c hc l p hgenus hslots hstable

end WP.Task2.CoefficientsWindows
