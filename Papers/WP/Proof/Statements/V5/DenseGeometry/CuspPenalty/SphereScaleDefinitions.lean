import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.AllocationDefinitions

noncomputable section
namespace WP.V5.DenseGeometry

section
-- Preserve the original exact numeral proof reference after its data-owner migration.
set_option linter.auxLemma false in
attribute [local instance] WP.V5.DenseGeometry.allocationDivisor._proof_1

/-- The exact positive genus-zero leading scale in HT Theorem 2.2.
The stable domain N>=3 is supplied at each use of this total expression. -/
def sphereLeadingScale (N : ℕ) : ℝ :=
  physicalP ^ (N - 3) * (N.factorial : ℝ) *
    Real.rpow ((N : ℝ) + 1) (-7 / 2 : ℝ) * xCritical ^ (-(N : ℤ))

end


end WP.V5.DenseGeometry
