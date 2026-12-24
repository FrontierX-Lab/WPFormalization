import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters
import Papers.WP.Proof.Coefficients.V5StableEnvelope.LiteralScale

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EnvelopeBridge
open WP.RandomGeometry WP.V5.Stage1.StableEnvelope

/-- Exact scale dictionary: the original normalized action and root are
unchanged, including the integer powers of four and action. -/
theorem literalScale_eq_endpoint (g p : ℕ) (x : ℝ) :
    literalScale g p x =
      (4 : ℝ)^(-(g : ℤ)) * Real.Gamma (complexity g p : ℝ) /
        Real.sqrt (complexity g p : ℝ) *
        endpointZ x ^ (-(complexity g p : ℤ)) *
        Real.rpow (endpointRho x) ((p : ℝ)/2) := by
  rw [literalScale,sourceAction_eq_Z]
  simp only [sourceRho,endpointZ,endpointRho,zpow_neg,zpow_natCast,inv_pow]
  ring

/-- The p=1 parent dictionary uses the SAME action in the real exponent,
not a replacement asymptotic scale. -/
theorem parentScale_eq_endpoint (g : ℕ) (hg : 1 ≤ g) (x : ℝ) :
    literalScale g 1 x =
      (4 : ℝ)^(-(g : ℤ)) * Real.Gamma (2*(g : ℝ)-1) /
        Real.sqrt (2*(g : ℝ)-1) *
        Real.rpow (endpointZ x) (-(2*(g : ℝ)-1)) *
        Real.sqrt (endpointRho x) := by
  have hZ : endpointZ x ^ (-(complexity g 1 : ℤ)) =
      Real.rpow (endpointZ x) (-(2*(g : ℝ)-1)) := by
    calc
      _ = Real.rpow (endpointZ x) (-(complexity g 1 : ℝ)) := by
        simpa only [Real.rpow_eq_pow] using
          (Real.rpow_neg_natCast (endpointZ x) (complexity g 1)).symm
      _ = _ := by rw [primitive_complexity g hg]
  rw [literalScale_eq_endpoint,hZ,primitive_complexity g hg]
  simp only [Nat.cast_one,Real.sqrt_eq_rpow,Real.rpow_eq_pow]

end WP.V5.DenseGeometry.EnvelopeBridge
