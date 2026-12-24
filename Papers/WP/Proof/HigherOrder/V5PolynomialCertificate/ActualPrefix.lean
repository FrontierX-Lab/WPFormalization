import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.Suprema

/-! A genuine producer for all input, moment, real-supremum and holomorphy
clauses of the exact polynomial certificate, with one common domain and M.
The four recursion inequalities and their exact analytic system remain separate. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining

theorem actual_polynomial_certificate_prefix (P : PsiTheory) :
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
          kernelReferenceDomain) := by
  obtain ⟨M0, hM0, hfinite⟩ := reference_suprema_finite_at_large_scale P
  obtain ⟨C0, Amax, M, hk, hM, hlarge, hgap, hsum, hC1, hmom⟩ :=
    kernel_moment_prefix P M0
  obtain ⟨K, A₀, hΩ, hΩv, hcover, hρ, hK, hA₀, hR, hunit, hraw,
    hR0, hR', hA, hAb, hcoef, hbound, hcrit, hmomA, hsmallA, hsmallB, hphysical⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      ComplexCanonical.common_complex_canonical_inputs))
  obtain ⟨T, hT, hsmall⟩ := hsmallB P
  have hhol := WP.HigherOrder.V5.canonical_holomorphy_from_actual_inputs
    kernelReferenceDomain hΩ P kernelReferenceRoot kernelReferenceRadius K A₀ T
    hρ hK hA₀ hT
    (fun l => (hcoef l).2.1) (fun l => (hcoef l).2.2.1)
    (fun z hz l => (hbound z hz l).2.1) (fun z hz l => (hbound z hz l).2.2)
    hA hAb (fun g d => (hsmallA P g d).1) hsmall
  have hnon : kernelReferenceDomain.Nonempty :=
    ⟨0, hcover 0 ⟨le_rfl, y₀_pos.le⟩⟩
  refine ⟨C0, Amax, M, coefficientSupSeries P kernelReferenceDomain M,
    hk, hM, hgap, hsum, hC1, hmom,
    coefficientSupSeries_represents P _ M (hfinite M hlarge),
    coefficientSupSeries_constant P _ hnon M, ?_, ?_⟩
  · intro j d _hd
    exact (hhol j).1 d
  · intro j p _hp
    exact ⟨(hhol j).2.1 p, (hhol j).2.2 p⟩

end WP.V5.PolynomialCertificate
