import Papers.WP.Proof.Geometry.ActualNativeFaces.AreaReindex
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Catalogue
import Papers.WP.Proof.Local.SupportCreator.Images

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.JointAreaAssembly
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.StrongTrace WP.V5.Stage1.FinitePrimitive

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
local notation "N" => catalogueNetwork B hc l s
variable [PreconnectedSpace (catalogueNetwork B hc l s).support]
  (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s, ¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "C" => graphFaces B hc l s z hz N (catalogueNetwork_support B hc l s) hNon

/-- The ORIGINAL physical catalogue produces its own collared RN, so every
actual face has the exact plane/physical-boundary-cylinder/proper-cusp
alternative. No classifier is assumed in a new source field. -/
theorem actual_catalogue_face_full_alternatives (c : C) :
    Nonempty ((graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c) ≃ₜ ℂ) ∨
      IsBoundaryFillingCylinder (Q).model (Q).boundary
        (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c) ∨
      IsCuspFillingCylinder (Q).model
        (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c) := by
  obtain ⟨D,hD,hC⟩ := actual_support_collared_neighborhood B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon (catalogueNetwork_axis B hc l s)
  exact face_full_alternatives B hc l s z hz N (catalogueNetwork_support B hc l s) hNon D hD hC c

/-- The SAME actual Q area is the sum of its actual graph-complement face
areas. This reuses the original graph-area-nullity/component partition;
no desired area bound or area-sum field is introduced. -/
theorem actual_catalogue_area_eq_tsum_faces :
    (Q).model.surface.area univ = ∑' c : C,
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N
        (catalogueNetwork_support B hc l s) hNon c) := by
  obtain ⟨D,hD,hC⟩ := actual_support_collared_neighborhood B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon (catalogueNetwork_axis B hc l s)
  let _ : Fintype C := Fintype.ofEquiv (D.rotation.BoundaryCycle N)
    (cycleFaceEquiv B hc l s z hz N (catalogueNetwork_support B hc l s) hNon D hD hC)
  have h := native_area_eq_sum_actual_faces B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon D hD hC
  simpa only [tsum_fintype] using h

/-- The true actual catalogue support has the SAME area as any normal
minimal support of that identical finite catalogue, by the existing
normal region/minimality dictionary. This is equality, not an assumed
area estimate or an inference from a perimeter bound. -/
theorem actual_catalogue_area_eq_supportingPieceData
    (P : SupportingPieceData B s) :
    (Q).model.surface.area univ = P.piece.model.surface.area univ :=
  WP.V5.SupportCreator.supportingPieceData_area_eq B s
    (CoreAmbientCut.actualSupportingPieceData B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon) P

end WP.V5.Stage1.JointAreaAssembly
