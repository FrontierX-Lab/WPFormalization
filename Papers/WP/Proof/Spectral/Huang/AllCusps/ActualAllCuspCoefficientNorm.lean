import Papers.WP.Proof.Spectral.Huang.AllCusps.AllCuspCoefficientNorm
import Papers.WP.Proof.External.Classical.HuangActualCoefficientNorm
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.SourceCuspPolynomiality

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ZeroCuspTransfer
open WP.External CriticalCountProof Polynomial

/-- The derived bound concerns the independently defined ACTUAL inverse-genus
family, not merely the interpolation polynomial or a newly chosen sequence. -/
theorem actual_coefficient_norm_all_cusps {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ∃ C0 cf : ℕ, 2 ≤ C0 ∧ 2 ≤ cf ∧
      ∀ (i Q n : ℕ) (p : Polynomial ℝ), 2 ≤ i → 1 ≤ Q →
        (Polynomial.X*p).natDegree ≤ Q →
        |huangCanonicalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
          (n+1:ℝ)^i * (((C0*(Q+i):ℕ):ℝ)^((2*cf+4)*i)) * huangPolynomialNorm b p := by
  obtain ⟨C0,cf,hC,hcf,hbound⟩ := original_coefficient_norm_all_cusps G H A b
  obtain ⟨L,B,_hL,_hB,_ha,ht⟩ := actual_bump_tests b
  refine ⟨C0,cf,hC,hcf,?_⟩
  intro i Q n p hi hQ hp
  have he := actualLimitCoefficients_eq_of_original G H A _ _ n
    (originalExpansionConstant_spec G H A).2 (i-1) (by omega)
    (polynomialTestInSpace b L B ht (Polynomial.X*p))
  rw [polynomialTestInSpace_coe] at he
  change huangCanonicalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))=_ at he
  rw [he]
  exact hbound i Q n p hi hQ hp

/-- Extrapolation applies to the actual coefficient family from the same normal source. -/
theorem actual_coefficient_norm_all_cusps_of_source_polynomiality {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (hpoly : SourceCuspPolynomiality G H A B W D) (b : HuangBump) :
    ∃ C₀ cf : ℕ, 2 ≤ C₀ ∧ 2 ≤ cf ∧
      ∀ (i Q n : ℕ) (p : Polynomial ℝ), 2 ≤ i → 1 ≤ Q →
        (Polynomial.X * p).natDegree ≤ Q →
        |huangCanonicalCoefficients G H A (i - 1) n (huangPolynomialTest b (Polynomial.X * p))| ≤
          (n + 1 : ℝ) ^ i * ((C₀ * (Q + i) : ℕ) : ℝ) ^ ((2 * cf + 4) * i) *
            huangPolynomialNorm b p := by
  obtain ⟨C, D₀, hC, _, hNorm⟩ := Classical.actual_source_coefficient_norm G H A B W D b
  exact coefficient_norm_all_cusps_of_polynomiality (huangCanonicalCoefficients G H A) b
    hpoly C D₀ hC hNorm

end WP.V5.Spectral.ZeroCuspTransfer
