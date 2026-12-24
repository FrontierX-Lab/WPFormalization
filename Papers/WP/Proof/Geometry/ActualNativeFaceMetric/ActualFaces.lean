import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.PlaneRegion
import Papers.WP.Proof.Geometry.ActualNativeFaces.Models

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeFaceMetric
open Set MeasureTheory _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaces

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- Exact actual face specialization. The plane model supplies only its
already-proved topology; section/interior/area/local metric are genuine
conclusions. This does not assume a global cover for the partial core. -/
theorem actual_plane_face_metric_lift
    (c : graphFaces B hc l s z hz N hN hNon)
    (he : Nonempty ((graphFaceRegion B hc l s z hz N hN hNon c) ≃ₜ ℂ)) :
    ∃ L : C(graphFaceRegion B hc l s z hz N hN hNon c,ℍ), IsOpenEmbedding L ∧
      (∀ p, OrbitSurface.projection K (L p) = J p.val) ∧
      (∀ p, (Q).model.surface.project (L p) = p.val) ∧
      range L ⊆ interior (Q).model.surface.domain ∧
      graphFaceRegion B hc l s z hz N hN hNon c ⊆ intrinsicInterior (Q).model ∧
      IsOpen (graphFaceRegion B hc l s z hz N hN hNon c) ∧
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) = volume (range L) ∧
      (∀ p, ∃ V : Set (graphFaceRegion B hc l s z hz N hN hNon c), IsOpen V ∧ p ∈ V ∧
        ∀ q ∈ V, ∀ r ∈ V,
          dist (L q) (L r) = dist (q.val : (Q).model.surface.Point) r.val) := by
  obtain ⟨e⟩ := he
  exact actual_planar_native_region_metric_lift B hc l s z hz N hN hNon _ e

/-- The original own actual model producer now supplies the plane branch's
TRUE metric lift and physical area identification internally. The other
branches retain their exact original boundary/cusp models; no cyclic metric,
period normalization or Stokes/area bound is claimed for them. -/
theorem actual_native_face_metric_alternatives
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t))
    (c : graphFaces B hc l s z hz N hN hNon) :
    (∃ L : C(graphFaceRegion B hc l s z hz N hN hNon c,ℍ), IsOpenEmbedding L ∧
      (∀ p, OrbitSurface.projection K (L p) = J p.val) ∧
      (∀ p, (Q).model.surface.project (L p) = p.val) ∧
      range L ⊆ interior (Q).model.surface.domain ∧
      graphFaceRegion B hc l s z hz N hN hNon c ⊆ intrinsicInterior (Q).model ∧
      IsOpen (graphFaceRegion B hc l s z hz N hN hNon c) ∧
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) = volume (range L) ∧
      (∀ p, ∃ V : Set (graphFaceRegion B hc l s z hz N hN hNon c), IsOpen V ∧ p ∈ V ∧
        ∀ q ∈ V, ∀ r ∈ V,
          dist (L q) (L r) = dist (q.val : (Q).model.surface.Point) r.val)) ∨
      WP.External.ShortFullFillingGeometry.IsBoundaryFillingCylinder (Q).model (Q).boundary
        (graphFaceRegion B hc l s z hz N hN hNon c) ∨
      WP.External.ShortFullFillingGeometry.IsCuspFillingCylinder (Q).model
        (graphFaceRegion B hc l s z hz N hN hNon c) := by
  obtain ⟨D,hD,hC⟩ := actual_support_collared_neighborhood B hc l s z hz N hN hNon ha
  rcases face_full_alternatives B hc l s z hz N hN hNon D hD hC c with hp | hb | hcusp
  · exact Or.inl (actual_plane_face_metric_lift B hc l s z hz N hN hNon c hp)
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr hcusp)

end WP.V5.Stage1.NativeFaceMetric
