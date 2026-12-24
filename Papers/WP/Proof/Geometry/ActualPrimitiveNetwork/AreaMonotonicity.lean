import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Support
import Papers.WP.Proof.External.NonsimpleAreaContainerDefinitions

/-! OWN small-support area transfer. This proof does not assume an area
bound or a classical target inhabitant: any actual normal containing region
has at least the area of the genuinely constructed minimal support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NonsimpleArea
open Set WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Stage1.PrimitiveNetwork

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (γ : B.curves.Primitive)

/-- Containment in every ordinary geodesic-boundary region is enough for
area monotonicity. No unproved normal boundary companion is required. -/
theorem actualNonsimpleSupport_area_le_container (hns : ¬SimpleTrace B γ)
    (Q : IntrinsicPiece B) (R : IntrinsicRegionData B Q)
    (hcont : B.curves.trace γ ⊆ Q.point '' intrinsicInterior Q.model) :
    (actualNonsimpleSupport B hc l γ hns).piece.model.surface.area univ ≤
      Q.model.surface.area univ := by
  let N := actualPrimitiveNetwork B hc l γ
  let : PreconnectedSpace N.support := actualPrimitiveNetwork_preconnected B hc l γ
  have hsub : (actualNonsimpleSupport B hc l γ hns).piece.point ''
      intrinsicInterior (actualNonsimpleSupport B hc l γ hns).piece.model ⊆
      Q.point '' intrinsicInterior Q.model := by
    have hmin := SupportMinimal.projected_core_image_minimal B hc l {γ}
      ((B.curves.representative γ).axis 0) (singleton_axis_point B γ) Q R
      (fun δ hδ => by obtain rfl := Finset.mem_singleton.mp hδ; exact hcont)
    exact (CoreAmbientCut.actualCorePiece_image B hc l {γ}
      ((B.curves.representative γ).axis 0) (singleton_axis_point B γ) N
      (actualPrimitiveNetwork_support_carrier B hc l γ)
      (Or.inr ⟨γ, Finset.mem_singleton_self γ, hns⟩)).subset.trans hmin
  rw [← (actualNonsimpleSupport B hc l γ hns).region.area_image, ← R.area_image]
  exact MeasureTheory.measure_mono hsub

end WP.V5.Stage1.NonsimpleArea
