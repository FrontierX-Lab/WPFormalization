import Papers.WP.Proof.Spectral.Huang.RecordSource.SharpRepetitionComplete
import Papers.WP.Proof.Spectral.Huang.RecordSource.EdgeSupportVolume
import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreSupport

/-! The universal claim formerly called `source_fibre_control` is false.
Keep the exact formula, with all original parameters and universes, for checking
the counterexample. No positive assertion is exported. The rejection is proved
in audit/v5/stage2/huang-integrals/counterexample/src/RejectLegacy.lean. -/

noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.RetainedProof MeasureTheory Set Real

def LegacyClaims.sourceFibreControl {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) : Prop :=
    ∃ K : ℝ,1≤K ∧ ∀(h a k:ℕ)(hs:Stable h (a+k)),1≤k → ∀p:CarrierPattern k,
      ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
      Measurable (edgeFibre A h a k hs p f T) ∧
      (∀y:p.Edge→ℝ,|edgeFibre A h a k hs p f T y|≤
        K*(carrierComplexity h a k:ℝ)*(1+T)*exp T*(sourceSupNorm f)) ∧
      (∀y:p.Edge→ℝ,(2*T<∑i,p.slotLengths y i ∨
          2*T/Real.pi<(carrierComplexity h a k:ℝ)) → edgeFibre A h a k hs p f T y=0) ∧
      volume (edgeSupport p T)≤ENNReal.ofReal ((1+2*T)^k) ∧
      volume (edgeSupport p T)≠⊤

end WP.V5.Spectral.RecordsProof
