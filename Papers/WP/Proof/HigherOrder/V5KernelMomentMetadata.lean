import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.KernelMoments

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining

lemma polynomial_kernel_control_enlarge (P : PsiTheory) (Ω : Set ℂ) (ρ c a c' : ℝ)
    (hk : PolynomialKernelControl P Ω ρ c a) (hcc : c ≤ c') :
    PolynomialKernelControl P Ω ρ c' a := by
  rcases hk with ⟨hΩ,hΩv,hsub,hcover,hρ,hc,hInf,ha,hA,hw,hd,hsmall⟩
  have hc' : 0 < c' := hc.trans_le hcc
  refine ⟨hΩ,hΩv,hsub,hcover,hρ,hc',hInf,ha,hA,?_,?_,?_⟩
  · intro z hz l
    exact (hw z hz l).trans (div_le_div_of_nonneg_right hcc (by positivity))
  · intro z hz d hD
    exact (hd z hz d hD).trans (div_le_div_of_nonneg_right hcc (by positivity))
  · intro g d hs z hz
    exact (hsmall g d hs z hz).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hc.le hcc _) (Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg _)))

lemma actual_kernel_moment_metadata_prefix (P : PsiTheory) :
    ∃ (Ω : Set ℂ) (ρ C0 Amax : ℝ) (M : ℕ),
      PolynomialKernelControl P Ω ρ C0 Amax ∧ 1 ≤ C0 ∧
      2 ≤ M ∧ Real.exp (2/(M : ℝ)) < ρ ∧
      Summable (fun n : ℕ => ρ⁻¹^n*Real.exp (2*((n : ℝ)+1)/(M : ℝ))) ∧
      0 < polynomialMomentConstant ρ C0 M ∧
      PolynomialMomentControl Ω M (polynomialMomentConstant ρ C0 M) := by
  obtain ⟨C0,Amax,hk⟩ := WP.V5.PolynomialCertificate.kernel_control_on_reference_domain P
  let C := max C0 1
  have hC : 1 ≤ C := le_max_right _ _
  have hkernel := polynomial_kernel_control_enlarge P kernelReferenceDomain kernelReferenceRadius
    C0 Amax C hk (le_max_left _ _)
  obtain ⟨M,hM,_,hgap⟩ := WP.V5.PolynomialCertificate.moment_scale_exists _ 2 hk.2.2.2.2.1
  have hM0 : 0 < M := by omega
  have hρ : 0 < kernelReferenceRadius := zero_lt_one.trans hk.2.2.2.2.1
  exact ⟨kernelReferenceDomain,kernelReferenceRadius,C,Amax,M,hkernel,hC,hM,hgap,
    WP.V5.PolynomialCertificate.exact_moment_series _ M hM0 hgap,
    WP.V5.PolynomialCertificate.moment_constant_pos _ C M hρ
      (lt_of_lt_of_le zero_lt_one hC) hM0 hgap,
    WP.V5.PolynomialCertificate.moment_control_of_kernel P _ _ _ _ hkernel M hM0 hgap⟩

end WP.HigherOrder.V5
