import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginCactusProposal.Horocycles

/-! UNINHABITED ordinary-source candidate. This is finite BC cactus only,
with physical lengths and canonical origin cusp; no midpoint/furthest-point,
relative-label, infinite, probability, area-root, or ball identification. -/
noncomputable section
namespace WP.V5.Brownian.BC.OriginCactusProposal
open Common
open WP.V5.Brownian.BC.Geometry

/-- Candidate for the fixed finite physical surface in BC §7.1 pp69–70,
Lemma32/proof. No arbitrary height, metric, measure or desired law is a field. -/
def PriorFiniteCactusTarget : Prop :=
  ∀ (t : StrictFiniteTree 0) (R : FiniteRealization t.val),
    LipschitzWith 1 (finiteSignedOriginDistance t.val R) ∧
    ∀ (a : List Bool) (v : Vertex (.inl t.val)), v.val=some a →
    ∀ (u w : Vertex (.inl t.val)), ¬(∃ p : List Bool, u.val=some p ∧ a.IsPrefix p) →
    (∃ p : List Bool, w.val=some p ∧ a.IsPrefix p) →
    ∀ z q : Triangle,
      max 0 (finiteSignedOriginDistance t.val R (pieceMap (.inl t.val) R.geometry.regular.metric u z)-
        finitePhysicalEdgeLevel t.val R v)+
      max 0 (finiteSignedOriginDistance t.val R (pieceMap (.inl t.val) R.geometry.regular.metric w q)-
        finitePhysicalEdgeLevel t.val R v) ≤
      dist (pieceMap (.inl t.val) R.geometry.regular.metric u z)
        (pieceMap (.inl t.val) R.geometry.regular.metric w q)

end WP.V5.Brownian.BC.OriginCactusProposal
