import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreBasics
import Papers.WP.Proof.Spectral.Huang.Classical.IntrinsicFibreEnvelope

/-! The universal claim formerly called `actual_edge_fibre_envelope` is false.
Keep the exact formula, with all original parameters and universes, for checking
the counterexample. No positive assertion is exported. The rejection is proved
in audit/v5/stage2/huang-integrals/counterexample/src/RejectLegacy.lean. -/

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP.External Set MeasureTheory

variable {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P} {H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:HuangCarrierGeometry G H)

def LegacyClaims.edgeFibreEnvelope : Prop :=
    ∃K:ℝ,1 ≤ K ∧ ∀(h a k:ℕ)(hs:WP.Stable h (a+k)),1 ≤ k → ∀p:CarrierPattern k,
      ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
      Measurable (edgeFibre A h a k hs p f T) ∧
      (∀y:p.Edge→ℝ,|edgeFibre A h a k hs p f T y| ≤
        K*(carrierComplexity h a k:ℝ)*(1+T)*Real.exp T*B) ∧
      ∀y:p.Edge→ℝ,y∉edgeSupport p T → edgeFibre A h a k hs p f T y=0

end WP.V5.Spectral.RetainedProof
