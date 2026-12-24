import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.ProfileActual

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem actual_four_coefficient_inequalities (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax : ℝ)
    (hk : PolynomialKernelControl P Ω ρ C0 Amax) (M : ℕ) (hM : 1 ≤ M)
    (C1 : ℝ) (hC1 : 0 ≤ C1) (hmom : PolynomialMomentControl Ω M C1)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a)
    (hconst : ∀ row, constantCoeff (a row) = 1) :
    0 < profileSourceConstant C1 C0 Amax ∧ 0 < genusSourceConstant M C0 Amax ∧
      CoefficientFourInequalities a (profileSourceConstant C1 C0 Amax)
        (C1/kernelNormInf Ω) (genusSourceConstant M C0 Amax) (Real.exp (12/(M : ℝ))) := by
  obtain ⟨hEpos,hE⟩ := actual_profile_inequality P Ω ρ C0 Amax hk M hM C1 hC1 hmom a ha hconst
  obtain ⟨hHpos,hH⟩ := actual_genus_inequality P Ω ρ C0 Amax hk M hM a ha hconst
  have hC := actual_cusp_inequality P Ω M hM C1 hC1 hmom hk.2.2.2.2.2.2.1 a ha
  have hG := actual_descent_inequality P Ω M hM a ha hconst
  exact ⟨hEpos,hHpos,fun j hj => ⟨hE j hj,hC j hj,hH j hj,hG j hj⟩⟩

theorem actual_four_rows_every_admissible_scale (P : PsiTheory) :
    ∃ C0 Amax : ℝ,
      PolynomialKernelControl P kernelReferenceDomain kernelReferenceRadius C0 Amax ∧
      (∀ j d, 1 ≤ d.length → AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j) kernelReferenceDomain) ∧
      (∀ j p, 1 ≤ p → AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j) kernelReferenceDomain ∧
        AnalyticOnNhd ℂ (fun z => ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j) kernelReferenceDomain) ∧
      ∀ M : ℕ, 2 ≤ M → Real.exp (2/(M : ℝ)) < kernelReferenceRadius →
        Summable (fun n : ℕ => kernelReferenceRadius⁻¹^n*Real.exp (2*((n : ℝ)+1)/(M : ℝ))) ∧
        0 < polynomialMomentConstant kernelReferenceRadius C0 M ∧
        PolynomialMomentControl kernelReferenceDomain M (polynomialMomentConstant kernelReferenceRadius C0 M) ∧
        ∃ a : FourSeries, RepresentsCoefficientSup P kernelReferenceDomain M a ∧
          (∀ row, constantCoeff (a row) = 1) ∧
          0 < profileSourceConstant (polynomialMomentConstant kernelReferenceRadius C0 M) C0 Amax ∧
          0 < genusSourceConstant M C0 Amax ∧
          CoefficientFourInequalities a
            (profileSourceConstant (polynomialMomentConstant kernelReferenceRadius C0 M) C0 Amax)
            (polynomialMomentConstant kernelReferenceRadius C0 M/kernelNormInf kernelReferenceDomain)
            (genusSourceConstant M C0 Amax) (Real.exp (12/(M : ℝ))) := by
  obtain ⟨C0,Amax,hk,hpa,hga,hall⟩ := actual_polynomial_cusp_descent_every_admissible_scale P
  refine ⟨C0,Amax,hk,hpa,hga,?_⟩
  intro M hM hgap
  obtain ⟨hsum,hC1,hmom,a,ha,hconst,_hC,_hG⟩ := hall M hM hgap
  obtain ⟨hEpos,hHpos,hfour⟩ := actual_four_coefficient_inequalities P _ _ C0 Amax hk M (by omega)
    _ hC1.le hmom a ha hconst
  exact ⟨hsum,hC1,hmom,a,ha,hconst,hEpos,hHpos,hfour⟩

end WP.V5.PolynomialCertificate.Completion
