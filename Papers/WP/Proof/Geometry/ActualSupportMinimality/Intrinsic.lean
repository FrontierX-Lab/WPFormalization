import Papers.WP.Proof.Geometry.ActualSupportMinimality.FiniteBoundary

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SupportMinimal
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint

/-- The actual ORIGINAL boundary classes, with parallel formal copies
deduplicated only for the auxiliary ambient cut. No formal-side budget is
inferred from this finite set. -/
def intrinsicBoundaryCut (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B) : Finset B.curves.Primitive := by
  classical
  exact Finset.univ.image (fun j : Fin Q.model.boundaries => Q.primitiveProjection (Q.boundary.curve j))

theorem intrinsic_frontier_eq_cut (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B)
    (R : IntrinsicRegionData B Q) :
    frontier (Q.point '' intrinsicInterior Q.model) = carrier B (intrinsicBoundaryCut B Q) := by
  classical
  rw [R.frontier_image]
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    refine mem_iUnion₂.mpr ⟨Q.primitiveProjection (Q.boundary.curve j), ?_, hj⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  · intro hp
    obtain ⟨γ, hγ, hpγ⟩ := mem_iUnion₂.mp hp
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hγ
    exact mem_iUnion.mpr ⟨j, he.symm ▸ hpγ⟩

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)

include hc l hz in
/-- The source supporting-image MINIMALITY implication is genuinely proved
against every existing intrinsic Q with its actual frontier realization.
No native-Q orientation/PSL identification, RN data or minimality field is
assumed. The result uses only Q's open image and exact finite frontier. -/
theorem projected_hull_image_minimal (Q : IntrinsicPiece B) (R : IntrinsicRegionData B Q)
    (hcont : ∀ γ ∈ s, B.curves.trace γ ⊆ Q.point '' intrinsicInterior Q.model) :
    B.surface.project '' interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z)) ⊆
      Q.point '' intrinsicInterior Q.model := by
  apply projected_hull_subset_of_finite_geodesic_frontier B hc l s z hz
    (intrinsicBoundaryCut B Q) _ Q.image_open (intrinsic_frontier_eq_cut B Q R)
  intro p hp
  obtain ⟨γ, hγ, hpγ⟩ := mem_iUnion₂.mp hp
  exact hcont γ hγ hpγ

/-- Same literal TRUE monodromy core image; this rewrite uses the proved
actual hull/core identity and adds no classical finite-type input. -/
theorem projected_core_image_minimal (Q : IntrinsicPiece B) (R : IntrinsicRegionData B Q)
    (hcont : ∀ γ ∈ s, B.curves.trace γ ⊆ Q.point '' intrinsicInterior Q.model) :
    B.surface.project '' interior (WP.V5.Local.CoreCover.coreDomain
      (CarrierHull.carrierPSLGroup B hc l s z hz)) ⊆ Q.point '' intrinsicInterior Q.model := by
  rw [← CarrierHull.liftedPathHull_eq_core B hc l s z hz]
  exact projected_hull_image_minimal B hc l s z hz Q R hcont

end WP.V5.Stage1.SupportMinimal
