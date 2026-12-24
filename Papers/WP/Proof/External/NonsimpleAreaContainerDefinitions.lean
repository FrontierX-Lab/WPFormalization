import Papers.WP.Proof.External.ShortIntrinsicRegionGeometry

/-! Uninhabited candidate for independent source review ONLY. Hide's
independently published Def4.10/Lemma4.11(3), printed22, supplies a containing
ordinary geodesic subsurface of small area. No actual support, minimality,
network/RN, formal perimeter, graph, recording or statistic is returned. -/
noncomputable section
universe u v
namespace WP.V5.Stage1.NonsimpleArea
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry

/-- Proposed ordinary existential consequence of Hide's construction. Its
intrinsic completion and region dictionary must describe the SAME ordinary
open subsurface, retaining formal sides even if ambient images coincide.
This definition is NOT an inhabitant, axiom, admission or source approval. -/
def SmallAreaContainerTarget : Prop :=
  ∀ (B : BorderedGeometry.{u,v}), B.surface.domain = univ →
    ∀ γ : B.curves.Primitive, ¬SimpleTrace B γ →
      ∃ Q : IntrinsicPiece B, IntrinsicRegionData B Q ∧
        B.curves.trace γ ⊆ Q.point '' intrinsicInterior Q.model ∧
        Q.model.surface.area univ ≤ ENNReal.ofReal (4 * B.curves.length γ)

end WP.V5.Stage1.NonsimpleArea
