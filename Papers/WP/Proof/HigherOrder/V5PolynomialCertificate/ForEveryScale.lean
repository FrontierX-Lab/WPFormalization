import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.CertifiedPrefix
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ScaleTransfer

/-! The actual two source inequalities, on a fixed common kernel domain and
constants, for every source-admissible natural M. No larger-scale restriction
is left in the producer's quantified conclusion. -/
set_option maxHeartbeats 3000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining

theorem actual_polynomial_cusp_descent_every_admissible_scale (P : PsiTheory) :
    ∃ C0 Amax : ℝ,
      PolynomialKernelControl P kernelReferenceDomain kernelReferenceRadius C0 Amax ∧
      (∀ j d, 1 ≤ d.length → AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j)
          kernelReferenceDomain) ∧
      (∀ j p, 1 ≤ p → AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j)
          kernelReferenceDomain ∧
        AnalyticOnNhd ℂ
        (fun z => ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j)
          kernelReferenceDomain) ∧
      ∀ M : ℕ, 2 ≤ M → Real.exp (2/(M : ℝ)) < kernelReferenceRadius →
        Summable (fun n : ℕ => kernelReferenceRadius⁻¹^n *
          Real.exp (2*((n : ℝ)+1)/(M : ℝ))) ∧
        0 < polynomialMomentConstant kernelReferenceRadius C0 M ∧
        PolynomialMomentControl kernelReferenceDomain M
          (polynomialMomentConstant kernelReferenceRadius C0 M) ∧
        ∃ a : FourSeries, RepresentsCoefficientSup P kernelReferenceDomain M a ∧
          (∀ row, PowerSeries.constantCoeff (a row) = 1) ∧
          (∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j (a .cusp) ≤ PowerSeries.coeff j
            (PowerSeries.C (polynomialMomentConstant kernelReferenceRadius C0 M /
              kernelNormInf kernelReferenceDomain)*formalExp 1*a .profile)) ∧
          (∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j (a .descent) ≤ PowerSeries.coeff j
            (PowerSeries.C (Real.exp (12/(M : ℝ)))*formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹)) := by
  obtain ⟨C0, Amax, hk⟩ := kernel_control_on_reference_domain P
  obtain ⟨_C, _A, _M, _a, _hk, _hM, _hgap, _hsum, _hC1, _hmom, _ha, _hc, hpa, hga⟩ :=
    actual_polynomial_certificate_prefix P
  have hnon : kernelReferenceDomain.Nonempty := by
    refine ⟨0, ?_⟩
    exact hk.2.2.2.1 0 ⟨le_rfl, y₀_pos.le⟩
  refine ⟨C0, Amax, hk, hpa, hga, ?_⟩
  intro M hM hgap
  have hMp : 0 < M := by omega
  have hρ : 0 < kernelReferenceRadius := by linarith [hk.2.2.2.2.1]
  have hC1 := moment_constant_pos _ _ M hρ hk.2.2.2.2.2.1 hMp hgap
  have hmom := moment_control_of_kernel P _ _ _ _ hk M hMp hgap
  let a := coefficientSupSeries P kernelReferenceDomain M
  have ha : RepresentsCoefficientSup P kernelReferenceDomain M a :=
    coefficientSupSeries_represents P _ M (reference_suprema_finite_every_scale P M)
  have hc : ∀ row, PowerSeries.constantCoeff (a row) = 1 :=
    coefficientSupSeries_constant P _ hnon M
  exact ⟨exact_moment_series _ M hMp hgap, hC1, hmom, a, ha, hc,
    actual_cusp_inequality P _ M (by omega) _ hC1.le hmom hk.2.2.2.2.2.2.1 a ha,
    actual_descent_inequality P _ M (by omega) a ha hc⟩

end WP.V5.PolynomialCertificate
