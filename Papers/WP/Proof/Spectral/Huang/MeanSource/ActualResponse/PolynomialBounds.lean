import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.QuadraticBounds
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialOrbitalLinear
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualExceptionalData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualResponse
open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource Real Polynomial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- INTERNAL finite algebra: the three fixed actual weighted values control
the complete original actual coefficient and W2. These three estimates are
intermediate obligations, not a new field or a whole response supplier. -/
theorem actual_polynomial_response_of_three {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (b:HuangBump)
    (E:ActualWeightedExtension G H A b) (n:ℕ) (p:Polynomial ℝ)
    (C1 C2 C3:ℝ)
    (h1:|E.functional 1 (fun x=>p.eval x)|≤C1)
    (h2:|E.functional 2 (fun x=>p.eval x)|≤C2)
    (h3:|E.functional 3 (fun x=>p.eval x)|≤C3) :
    |huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))|≤
      (6*C1+8*C2+3*C3)*(n+1:ℝ)^2 ∧
    |correctionW2 G H A (huangPolynomialTest b (Polynomial.X*p))|≤C1+2*C2+C3 := by
  obtain ⟨L,T,_hL,_hT,_ha,ht⟩ := actual_bump_tests b
  let f:HuangTestSpace := polynomialTestInSpace b L T ht (Polynomial.X*p)
  have hf : (f:ℝ→ℝ)=huangPolynomialTest b (Polynomial.X*p) :=
    polynomialTestInSpace_coe b L T ht (Polynomial.X*p)
  have he (j:ℕ) (hj:1≤j) : firstCorrection G H A j f=E.functional j (fun x=>p.eval x) := by
    rw [E.polynomial j hj]
    exact congrArg (fun q:ℝ→ℝ=>huangCanonicalCoefficients G H A 1 j q) hf
  have hh := actual_first_correction_bound_of_three G H A B W D n f C1 C2 C3
    (by rw [he 1 le_rfl];exact h1) (by rw [he 2 (by norm_num)];exact h2)
    (by rw [he 3 (by norm_num)];exact h3)
  simpa only [firstCorrection,hf] using hh

end WP.V5.Spectral.ActualResponse
