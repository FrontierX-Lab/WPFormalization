import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.NormalQuadraticWaist
open WP WP.External WP.V5.Spectral.RetainedProof WP.V5.Spectral.CriticalCountProof
  WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
  WP.V5.Spectral.NativeQuadraticWaistProof WP.V5.Spectral.OrbitalQuadraticNativeProof
  MeasureTheory Set Real Polynomial
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- One common physical support scale precedes every polynomial. The actual
weighted distribution moments equal the original native waist integral;
no exceptional-measure or spectral-model equality is an input. -/
theorem exists_actual_weighted_native_waist_moments {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (b : HuangBump) (E : ActualWeightedExtension G H A b) :
    ∃ L : ℝ,1 ≤ L ∧ ∀ p : Polynomial ℝ,
      E.functional 3 (fun x=>p.eval x)-2*E.functional 2 (fun x=>p.eval x)+
        E.functional 1 (fun x=>p.eval x)=
        ∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*
          (literalWaistRepetitions (huangPolynomialTest b (Polynomial.X*p)) s+
            nativeTwoCuspFilling G A (by decide) (huangPolynomialTest b (Polynomial.X*p))
              (((Polynomial.X*p).natDegree : ℝ)*L) s) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A Bsrc Wsrc Dsrc b
  refine ⟨d.length,d.length_ge_one,?_⟩
  intro p
  let q : Polynomial ℝ := Polynomial.X*p
  let f : HuangTestSpace := polynomialTestInSpace b d.length d.bound d.convolution_tests q
  have hcoe : (f : ℝ→ℝ)=huangPolynomialTest b q := polynomialTestInSpace_coe _ _ _ _ _
  have hf : HuangTest f ((q.natDegree : ℝ)*d.length) ((∑j∈q.support,|q.coeff j|)*d.bound) := by
    rw [hcoe]
    exact polynomial_test_admissible b d.length d.bound (by linarith [d.length_ge_one])
      d.bound_nonneg d.convolution_tests q q.natDegree le_rfl
  have hs := source_correction_w2_single_native_waist_integral G H A Bsrc Wsrc Dsrc 1 le_rfl
    f ((q.natDegree : ℝ)*d.length) ((∑j∈q.support,|q.coeff j|)*d.bound) hf
  rw [hcoe] at hs
  have he : E.functional 3 (fun x=>p.eval x)-2*E.functional 2 (fun x=>p.eval x)+
      E.functional 1 (fun x=>p.eval x)=correctionW2 G H A (huangPolynomialTest b q) := by
    rw [E.polynomial 3 (by decide) p,E.polynomial 2 (by decide) p,E.polynomial 1 (by decide) p]
    rfl
  exact he.trans hs

/-- Literal source positive-power moment identity. One scale precedes all
j>=1; the zero convolution power is not represented by a fake function. -/
theorem exists_actual_positive_power_native_waist_moments {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (b : HuangBump) (E : ActualWeightedExtension G H A b) :
    ∃ L : ℝ,1 ≤ L ∧ ∀ j : ℕ,1 ≤ j →
      E.functional 3 (fun x=>x^(j-1))-2*E.functional 2 (fun x=>x^(j-1))+
        E.functional 1 (fun x=>x^(j-1))=
        ∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*
          (literalWaistRepetitions (huangConvolutionTest b j) s+
            nativeTwoCuspFilling G A (by decide) (huangConvolutionTest b j) ((j:ℝ)*L) s) := by
  obtain ⟨L,hL,h⟩ := exists_actual_weighted_native_waist_moments G H A Bsrc Wsrc Dsrc b E
  refine ⟨L,hL,?_⟩
  intro j hj
  have hp : (Polynomial.X:Polynomial ℝ)*Polynomial.X^(j-1)=Polynomial.X^j := by
    rw [←pow_succ']
    congr 1
    omega
  simpa only [hp,polynomialTest_X_pow,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.natDegree_X_pow] using h (Polynomial.X^(j-1))

end WP.V5.Spectral.NormalQuadraticWaist
