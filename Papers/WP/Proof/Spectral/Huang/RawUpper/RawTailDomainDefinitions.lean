import Papers.WP.Proof.Spectral.Huang.RawUpper.HuangCarrierTails
import Papers.WP.Proof.Spectral.CriticalDeepAbsorption

noncomputable section
namespace WP.V5.Spectral
def carrierComplexity (h₀ a₀ k : ℕ) : ℕ := 2 * h₀ + a₀ + k - 2
def carrierOrder (h₀ a₀ k R : ℕ) : ℕ := R + carrierComplexity h₀ a₀ k + 1
def ambientFactorialIndex (g n : ℕ) : ℕ := 2 * g + n - 3

/-- Only elementary linear-domain inequalities from Huang's proof, not a tail estimate. -/
def RawTailDomain (g n m R J : ℕ) : Prop :=
  128 * (R + m + 1) * (n + 1) ≤ g ∧
  g ≤ ambientFactorialIndex g n ∧ ambientFactorialIndex g n ≤ 3 * g ∧
  g + max m (R + 1) ≤ ambientFactorialIndex g n + 1 ∧
  R + m + 1 ≤ J ∧
  (ambientFactorialIndex g n : ℝ) / (128 * (n + 1 : ℝ)) ≤ J ∧
  2 * J ≤ ambientFactorialIndex g n ∧
  J = ⌊(ambientFactorialIndex g n : ℝ) / (64 * (n + 1 : ℝ))⌋₊


end WP.V5.Spectral
