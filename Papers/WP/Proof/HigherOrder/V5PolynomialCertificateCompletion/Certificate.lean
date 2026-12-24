import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.ActualFourRows
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.ActualDomination

/-! The unchanged exact polynomial four-majorant certificate, on the full
reference domain for every source-admissible natural scale. -/
set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining

theorem actual_polynomial_certificates_every_admissible_scale (P : PsiTheory) :
    ∃ C0 Amax : ℝ, PolynomialKernelControl P kernelReferenceDomain kernelReferenceRadius C0 Amax ∧
      ∀ M : ℕ, 2 ≤ M → Real.exp (2/(M : ℝ)) < kernelReferenceRadius →
        ∃ (C B0 : ℝ) (a star : FourSeries),
          PolynomialCoefficientCertificate P kernelReferenceDomain kernelReferenceRadius C0 Amax
            (profileSourceConstant (polynomialMomentConstant kernelReferenceRadius C0 M) C0 Amax)
            (genusSourceConstant M C0 Amax) C B0 M a star := by
  obtain ⟨C0,Amax,hk,hpa,hga,hall⟩ := actual_four_rows_every_admissible_scale P
  refine ⟨C0,Amax,hk,?_⟩
  intro M hM hgap
  obtain ⟨hsum,hC1,hmom,a,ha,hconst,hb1,hb3,hfour⟩ := hall M hM hgap
  have hpositive : ∀ row, psPositive (a row) := fun row j => (ha row j).2.1
  have hb2 : 0 < polynomialMomentConstant kernelReferenceRadius C0 M/kernelNormInf kernelReferenceDomain :=
    div_pos hC1 hk.2.2.2.2.2.2.1
  obtain ⟨star,C,B0,hC,hB0,hsys,hunique,hanalytic,hbounds,hHG⟩ :=
    four_inequalities_have_exact_analytic_majorant a hpositive hconst _ _ _ _
      hb1.le hb2.le hb3.le (Real.exp_pos _).le hfour
  refine ⟨C,B0,a,star,?_⟩
  exact ⟨hk,hM,hgap,hsum,hC1,hmom,hb1,hb3,hC,hB0,ha,hconst,hfour,hsys,hunique,
    hanalytic,hbounds,hHG,hpa,hga⟩

theorem actual_polynomial_coefficient_four_majorants (P : PsiTheory) :
    ∃ (Ω : Set ℂ) (ρ C0 Amax b1 b3 C B0 : ℝ) (M : ℕ) (a star : FourSeries),
      PolynomialCoefficientCertificate P Ω ρ C0 Amax b1 b3 C B0 M a star := by
  obtain ⟨C0,Amax,hk,hall⟩ := actual_polynomial_certificates_every_admissible_scale P
  obtain ⟨M,hM,_hlower,hgap⟩ := moment_scale_exists kernelReferenceRadius 0 hk.2.2.2.2.1
  obtain ⟨C,B0,a,star,hcert⟩ := hall M hM hgap
  exact ⟨kernelReferenceDomain,kernelReferenceRadius,C0,Amax,_,_,C,B0,M,a,star,hcert⟩

end WP.V5.PolynomialCertificate.Completion
