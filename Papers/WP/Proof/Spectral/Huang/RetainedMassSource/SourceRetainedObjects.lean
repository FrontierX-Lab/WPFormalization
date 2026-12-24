import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalSpectralObjects

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedMassSource
open WP WP.External WP.V5.Local.WPSource MeasureTheory

/-- Literal retained mass of any actual eigenfunction, on precisely the same
source curve surface and full width-one cusp truncation as the trace. -/
def sourceRetainedMass {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
    (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))(L:ℝ)(Q:ℕ)
    (φ:(A.ambient.model g n X).surface.Point→ℂ) : ℝ :=
  ∫p in DetectorProof.truncation A B W g n hs X (DetectorProof.truncationHeight L Q),
    Complex.normSq (φ p) ∂(A.ambient.model g n X).surface.area

end WP.V5.Spectral.RetainedMassSource
