import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry

/-! The universal claim formerly called `classical_intrinsic_fibre_envelope` is false.
Keep the exact formula, with all original parameters and universes, for checking
the counterexample. No positive assertion is exported. The rejection is proved
in audit/v5/stage2/huang-integrals/counterexample/src/RejectLegacy.lean. -/

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP.External Real

def LegacyClaims.intrinsicFibreEnvelope {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H) : Prop :=
    ∃ K:ℝ,1 ≤ K ∧ ∀(h a k:ℕ)(hs:WP.Stable h (a+k)),1 ≤ k →
      ∀x:Fin k→ℝ,(∀i,0<x i) → ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
      |huangCarrierFibre G A.bordered h a k hs x f T| ≤
        K*(carrierComplexity h a k:ℝ)*(1+T)*exp T*B ∧
      (2*T<∑i,x i → huangCarrierFibre G A.bordered h a k hs x f T=0) ∧
      (2*T/Real.pi<(carrierComplexity h a k:ℝ) →
        huangCarrierFibre G A.bordered h a k hs x f T=0)

end WP.V5.Spectral.RetainedProof
