import Papers.WP.Proof.External.ShortIntrinsicCompletionGeometry

/-! Uninhabited TYPE-only ordinary completion proposal. The SAME open image
is equipped with its intrinsic path-length metric, never the ambient restricted
metric. The normal record-to-classical-completion dictionary is not assumed
as a new result field and is not declared proved here. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Proposals.IntrinsicCompletion
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortIntrinsicCompletionGeometry

/-- Existing actual quotient/local-isometry/full-boundary data, with the
normal companions of BOTH pieces. No pants, tag, support or count output. -/
def GenericSameImageCompletionTarget : Prop :=
  ∀ (B : BorderedGeometry.{u,v}) (_hc : B.surface.domain=univ)
    (P Q : IntrinsicPiece B),
    IntrinsicRegionData B P → IntrinsicBoundaryData B P →
    IntrinsicRegionData B Q → IntrinsicBoundaryData B Q →
    (intrinsicInterior P.model).Nonempty →
    P.point '' intrinsicInterior P.model=Q.point '' intrinsicInterior Q.model →
    Nonempty (SameImageCompletionData P Q)

end WP.V5.Proposals.IntrinsicCompletion
