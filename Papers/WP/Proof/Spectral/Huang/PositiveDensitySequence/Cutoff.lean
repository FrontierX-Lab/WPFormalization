import Papers.WP.Proof.Spectral.Huang.PositiveDensityRadon.ActualSource
import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Literal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensitySequence
open WP.External WP.V5.Task2.CriticalMoving CriticalCountProof CriticalMeanProof
open PositiveDensityLimit Set Polynomial

/-- The EXACT finite-Q scalar from Appendix V.2. The support length is
retained explicitly until its genuine cutoff-independence proof is used. -/
def approximationValue {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (lam : ℝ) (psi : ℝ → ℝ) (Q : ℕ) : ℝ :=
  WP.V5.Stage1.PositiveFunctional.orbitalFunctional A.bordered lam
    (huangPolynomialTest b (Polynomial.X*shiftedChebyshevTruncation (huangMultiplierA b)
      (testQuotient psi) (Q+1))) (((Q+1 : ℕ) : ℝ)*d.length)

lemma approximation_value_cutoff_independent {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (b : HuangBump) (d1 d2 : HuangPolynomialData G H A b) (lam : ℝ) (psi : ℝ → ℝ) (Q : ℕ) :
    approximationValue G H A b d1 lam psi Q=approximationValue G H A b d2 lam psi Q := by
  let p := Polynomial.X*shiftedChebyshevTruncation (huangMultiplierA b) (testQuotient psi) (Q+1)
  have hdeg : p.natDegree≤Q+1 := SmoothCertificate.times_X_natDegree _ _ _ (by omega)
  have h1 := polynomial_test_admissible b d1.length d1.bound (by linarith [d1.length_ge_one])
    d1.bound_nonneg d1.convolution_tests p (Q+1) hdeg
  have h2 := polynomial_test_admissible b d2.length d2.bound (by linarith [d2.length_ge_one])
    d2.bound_nonneg d2.convolution_tests p (Q+1) hdeg
  exact WP.V5.Stage1.PositiveFunctional.orbitalFunctional_cutoff_independent A.bordered lam
    (huangPolynomialTest b p) (((Q+1 : ℕ) : ℝ)*d1.length) (((Q+1 : ℕ) : ℝ)*d2.length)
    h1.2.2.2.2.2 h2.2.2.2.2.2

end WP.V5.Spectral.PositiveDensitySequence
