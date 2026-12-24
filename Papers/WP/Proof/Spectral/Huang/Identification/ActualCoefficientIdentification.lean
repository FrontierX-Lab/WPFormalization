import Papers.WP.Proof.Spectral.Huang.Identification.FinitePrefixUniqueness
import Papers.WP.Proof.Spectral.Huang.Identification.FiniteOrbitalRemainder
import Papers.WP.Proof.Spectral.Huang.Identification.CanonicalOrbitalRemainder
import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualCanonicalBridge

noncomputable section
universe u v w
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External RetainedProof CriticalCountProof Filter Finset Real
open scoped Topology

/-- Literal finite coefficient integrals equal the actual canonical expected
inverse-genus limits. Fixed-n comparison is used ONLY for uniqueness; the
previous all-E error estimate remains uniform in every ambient n. No R/T
consistency of the finite construction is a premise. -/
theorem actual_finite_coefficient_eq_canonical {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (n R j:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hj:1 ≤ j)(hjR:j ≤ R)(hf:HuangTest f T B) :
    actualFiniteOrbitalCoefficient G A n R j f T=huangCanonicalCoefficients G H A j n f := by
  have ha:=actual_finite_orbital_fixed_remainder G H A n R f T B hf
  have hb:=actual_limit_orbital_fixed_remainder G H A n R f T B hf
  have hh:=fixed_finite_inverse_coefficients_unique (fun g=>huangOrbitalExpectation G H g n f T)
    (fun g:ℕ=>(g:ℝ)) (finiteOrbitalSeries G A n R f T) (limitOrbitalSeries G H n f) R
    (tendsto_natCast_atTop_atTop (R:=ℝ)) ha hb j hjR
  simpa only [finiteOrbitalSeries,limitOrbitalSeries,ite_eq_right (show j≠0 by omega),
    huangCanonicalCoefficients] using hh

end WP.V5.Spectral.CoefficientIdentification
