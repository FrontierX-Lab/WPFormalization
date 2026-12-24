import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeTVApplication.NativeCoupling
import Papers.WP.Proof.Probability.V5MeasureTotalVariation

/-! Exact event-supremum TV on the SAME full native root-decorated measures.
Probability/finiteness proofs are separate theorems, never DATA in the
scalar. Index k means valid total size n=k+2, native N=k+1. -/
noncomputable section
namespace WP.V5.Brownian.BC.RawRootDecorationTV
open Common VertexRoot StarFactor MeasureTheory
open WP.V5.Brownian.Classical

/-- All root angles, associated vertex/corner/triangle-area mark, every
finite other child and the actual finite cemetery remain in the measures. -/
def completeEventTV (k : ℕ) : ℝ :=
  measureTotalVariationDistance (finiteCompleteLaw (k+2))
    (infiniteCompleteDecorationLaw.map Sum.inr)

/-- Exact scalar bridge. The OLD side deliberately still has its original
probability-proof DATA, so this bridge is not a clean-TYPE endpoint. -/
theorem completeEventTV_eq_old (k : ℕ) :
    completeEventTV k = NativeTVApplication.nativeTailTotalVariation k := rfl

end WP.V5.Brownian.BC.RawRootDecorationTV
