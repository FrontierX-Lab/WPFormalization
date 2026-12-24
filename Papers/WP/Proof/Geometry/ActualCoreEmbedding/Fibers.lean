import Papers.WP.Proof.Geometry.ActualCoreEmbedding.Separation

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreEmbedding
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)

/-- ORIGINAL projection fibers on the actual carrier hull INTERIOR are
precisely TRUE monodromy orbits. No core embedding is assumed. -/
theorem original_projection_fibers_on_hull_interior (x y : ℍ)
    (hx : x ∈ interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z)))
    (hy : y ∈ interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z))) :
    B.surface.project x = B.surface.project y ↔
      ∃ a : l.group, a ∈ CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz ∧ a • x = y := by
  constructor
  · intro he
    obtain ⟨a, ha⟩ := (CoherentLift.source_lift_projection_eq_iff B.surface hc l x y).mp he
    change a • x = y at ha
    have hmem : a ∈ CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz := by
      by_contra hn
      have hd := deck_hull_interiors_disjoint B hc l s z hz a hn
      have hy' : y ∈ interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s (a • z))) := by
        rw [deck_hull_interior_image B hc l s z a]
        exact ⟨x, hx, ha⟩
      exact Set.disjoint_left.mp hd hy hy'
    exact ⟨a, hmem, ha⟩
  · rintro ⟨a, _, he⟩
    rw [← he, CarrierMonodromy.source_project_smul B.surface hc l]

theorem original_projection_fibers_on_core_interior (x y : ℍ)
    (hx : x ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (hy : y ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) :
    B.surface.project x = B.surface.project y ↔
      ∃ a : l.group, a ∈ CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz ∧ a • x = y := by
  rw [← CarrierHull.liftedPathHull_eq_core B hc l s z hz] at hx hy
  exact original_projection_fibers_on_hull_interior B hc l s z hz x y hx hy

end WP.V5.Stage1.CoreEmbedding
