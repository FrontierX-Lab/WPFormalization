import Papers.WP.Proof.Spectral.Huang.Identification.FixedAllTailBounds
import Papers.WP.Proof.Spectral.Huang.FixedTailScalars.RawTailEventually
import Papers.WP.Proof.Spectral.Huang.FixedTailScalars.PolynomialExpDecay

noncomputable section
universe u v
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External Filter

/-- Concrete actual fixed-n tail theorem: both independent numerical
hypotheses of the assembly are discharged by genuine Mathlib proofs. -/
theorem actual_fixed_tail_bounds (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (n R:ℕ)(T:ℝ)(hT:0 ≤ T) : ∃K:ℝ,0 ≤ K ∧
      ∀ᶠg:ℕ in atTop,ActualTailBounds G g n R T (K/(g:ℝ)^(R+1)) :=
  actual_fixed_tail_bounds_from_numerics P G raw_tail_domain_eventually
    polynomial_exp_decay_eventually n R T hT

end WP.V5.Spectral.CoefficientIdentification
