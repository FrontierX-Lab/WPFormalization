import Papers.WP.Proof.External.Classical.HuangActualExpansion
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.ActualSourceCoefficientNormFromPolynomiality
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.ActualCuspKernelAssembly
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LocalShiftedCuspPolynomial

/-! ONE exact independently approved prior input. Root approval
77a3ee7b168c47a576d35a2e0fbef9c62530e6418883e80c905a7b49cc6cc47b:
Huang2611.01477v1 fullLemma6.7 pp52–53, including its same-source positive
trace/first-moment input reviewed at p47. The actual coefficient data are
independent of any selected expansion proof. No old weak header is licensed. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.Classical
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- All i>=2,Q/n>=1, no i<=Q restriction and exact N* quotient norm.
The coefficient uses the original marked and bordered source. -/
theorem actual_source_coefficient_norm {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    ActualSupplierTargets.actual_source_coefficient_norm_target G H A B W D b := by
  have hp := NormalBorderedRetained.sourceCuspPolynomiality_of_shifted_and_nonseparating G H A B W D
    (fun j _ x hx => LeadingPantsVolumeProof.nonseparatingVolumeCoefficient_cusp_polynomial G j x hx.le)
    (fun H₀ δ a k j x hk _ hd hx =>
      LeadingPantsVolumeProof.localShiftedCoefficient_cusp_polynomial G H₀ δ a k j x hk hd hx)
  obtain ⟨C₀,D₀,hC,hD,hN⟩ := CoefficientComposite.actual_source_coefficient_norm_on_polynomial_orders
    G H A B W D (fun _ => True) (actual_source_orbital_expansion G H A B W D)
    (fun i hi _ f => by
      obtain ⟨q,hq,he⟩ := hp (i-1) (by omega) f
      exact ⟨q,hq.trans (by omega),he⟩) b
  exact ⟨C₀,D₀,hC,hD,fun i Q n p hi hQ hn hd => hN i Q n p hi trivial hQ hn hd⟩

end WP.V5.Spectral.Classical
