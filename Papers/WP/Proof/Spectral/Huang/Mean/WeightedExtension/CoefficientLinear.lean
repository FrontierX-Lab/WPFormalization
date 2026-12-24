import Papers.WP.Proof.Spectral.Huang.Classical.HuangCoefficientNormExternal
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialOrbitalLinear

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.WeightedExtension
open WP.External CriticalCountProof Polynomial

lemma exists_coefficientLinear {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump)
    (n : ℕ) : ∃ F : Polynomial ℝ →ₗ[ℝ] ℝ, ∀ p : Polynomial ℝ,
      F p = originalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p)) := by
  obtain ⟨L,B,_hL,_hB,_ha,ht⟩ := actual_bump_tests b
  let F := (originalCanonicalCoefficientLinear G H A n 1).comp
    ((polynomialTestInSpace b L B ht).comp (LinearMap.mulLeft ℝ (Polynomial.X:Polynomial ℝ)))
  refine ⟨F,?_⟩
  intro p
  change originalCanonicalCoefficientLinear G H A n 1
    (polynomialTestInSpace b L B ht (Polynomial.X*p)) = _
  simpa only [polynomialTestInSpace_coe] using
    originalCanonicalCoefficientLinear_apply G H A n 1 le_rfl
      (polynomialTestInSpace b L B ht (Polynomial.X*p))

/-- The actual first original orbital coefficient, as a proved linear map. -/
def coefficientLinear {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (b : HuangBump) (n : ℕ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  Classical.choose (exists_coefficientLinear G H A b n)

lemma coefficientLinear_apply {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (b : HuangBump) (n : ℕ) (p : Polynomial ℝ) :
    coefficientLinear G H A b n p =
      originalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p)) :=
  Classical.choose_spec (exists_coefficientLinear G H A b n) p

end WP.V5.Spectral.WeightedExtension
