import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ExactCusp

/-! The proved portion of the exact polynomial certificate, as one actual
producer with only the numerical PsiTheory parameter. This deliberately does
not claim the unresolved profile/genus inequalities or four-system solution. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining

theorem actual_polynomial_prefix_with_cusp_descent (P : PsiTheory) :
    ∃ C0 Amax : ℝ, ∃ M : ℕ, ∃ a : FourSeries,
      PolynomialKernelControl P kernelReferenceDomain kernelReferenceRadius C0 Amax ∧
      2 ≤ M ∧ Real.exp (2/(M : ℝ)) < kernelReferenceRadius ∧
      Summable (fun n : ℕ => kernelReferenceRadius⁻¹^n *
        Real.exp (2*((n : ℝ)+1)/(M : ℝ))) ∧
      0 < polynomialMomentConstant kernelReferenceRadius C0 M ∧
      PolynomialMomentControl kernelReferenceDomain M
        (polynomialMomentConstant kernelReferenceRadius C0 M) ∧
      RepresentsCoefficientSup P kernelReferenceDomain M a ∧
      (∀ row, PowerSeries.constantCoeff (a row) = 1) ∧
      (∀ j d, 1 ≤ d.length → AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j)
          kernelReferenceDomain) ∧
      (∀ j p, 1 ≤ p → AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j)
          kernelReferenceDomain ∧
        AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j)
          kernelReferenceDomain) ∧
      (∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j (a .cusp) ≤ PowerSeries.coeff j
        (PowerSeries.C (polynomialMomentConstant kernelReferenceRadius C0 M /
          kernelNormInf kernelReferenceDomain)*formalExp 1*a .profile)) ∧
      (∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j (a .descent) ≤ PowerSeries.coeff j
        (PowerSeries.C (Real.exp (12/(M : ℝ)))*formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹)) := by
  obtain ⟨C0, Amax, M, a, hk, hM, hgap, hsum, hC1, hmom, ha, hc, hpa, hga⟩ :=
    actual_polynomial_certificate_prefix P
  exact ⟨C0, Amax, M, a, hk, hM, hgap, hsum, hC1, hmom, ha, hc, hpa, hga,
    actual_cusp_inequality P _ M (by omega) _ hC1.le hmom hk.2.2.2.2.2.2.1 a ha,
    actual_descent_inequality P _ M (by omega) a ha hc⟩

end WP.V5.PolynomialCertificate
