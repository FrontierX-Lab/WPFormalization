import Papers.WP.Proof.Geometry.ActualCarrierInterior.Cyclic
import Papers.WP.Proof.Geometry.CarrierPrimitiveAxes.Nonannular

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CarrierInterior
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

include hc l hz N hN hNon

/-- The PROVED noncyclic image of the original nonannular carrier rules
out every boundary-wall contact. Its primitive hyperbolic witness is an
actual based conjugate of an original carried curve. -/
theorem original_carrier_avoids_wall (C : Set ℍ) (hC : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (hPC : CarrierHull.liftedPathCarrier B s z ⊆ C) :
    Disjoint (CarrierHull.liftedPathCarrier B s z) i.val := by
  rw [Set.disjoint_left]
  intro x hx hxi
  have hePC := CarrierWall.original_pathComponent_eq_wall B hc l s z C hC o ho i hPC ⟨x, hx, hxi⟩
  obtain ⟨P, hP, _⟩ := i.property
  have hzN : B.surface.project z ∈ N.support := hN.symm ▸ hz
  have heH : CarrierMonodromy.carrierDeckGroup B.surface hc l N.support z hzN =
      CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz := by congr 1
  have hnot := CarrierAxes.carrierDeckGroup_not_isCyclic_of_nonannular B hc l s N hN hNon z hzN
  rw [heH] at hnot
  obtain ⟨γ, hγ, _⟩ := mem_iUnion₂.mp hz
  have htrace : B.curves.trace γ ⊆ N.support := by
    rw [hN]
    exact fun _ hp => mem_iUnion₂.mpr ⟨γ, hγ, hp⟩
  obtain ⟨d, hd, _⟩ := CarrierAxes.exists_based_primitive_axis B.surface hc B.curves l N z hzN γ htrace
  let g := d * CarrierAxes.axisElement B.surface B.curves l γ * d⁻¹
  have hg : g ∈ CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz := heH ▸ hd
  have hgt : 2 < |Matrix.trace (g : SL(2, ℝ)).val| := by
    change 2 < |Matrix.trace ((d : SL(2, ℝ)) *
      (CarrierAxes.axisElement B.surface B.curves l γ : SL(2, ℝ)) * (d : SL(2, ℝ))⁻¹).val|
    rw [Axial.trace_conjugate]
    exact CarrierAxes.axisElement_hyperbolic B.surface B.curves l γ
  have hprim := CarrierAxes.conjugate_primitive (CarrierAxes.axisElement B.surface B.curves l γ) d
    (CarrierAxes.axisElement_primitive B.surface B.curves l γ)
  have hpres : ∀ a ∈ CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz,
      ∀ t : ℝ, (a : SL(2, ℝ)) • Axial.conjugateAxis P t ∈ range (Axial.conjugateAxis P) := by
    intro a ha t
    have ha' : a ∈ MulAction.stabilizer l.group (CarrierHull.liftedPathCarrier B s z) := by
      change a ∈ MulAction.stabilizer l.group (pathComponentIn (B.surface.project ⁻¹' carrier B s) z)
      rw [← CarrierMonodromy.carrierDeckGroup_eq_path_stabilizer B.surface hc l (carrier B s) z hz]
      exact ha
    change a • CarrierHull.liftedPathCarrier B s z = CarrierHull.liftedPathCarrier B s z at ha'
    rw [hePC, ← hP] at ha'
    change a • Axial.conjugateAxis P t ∈ range (Axial.conjugateAxis P)
    rw [← ha']
    exact Set.mem_smul_set.mpr ⟨_, mem_range_self t, rfl⟩
  exact hnot (isCyclic_of_preserves_line l.group _ P hpres g hg hgt hprim)

/-- Original nonannular finite carrier lies in the actual INTERIOR of any
nondegenerate closed geodesically bounded convex domain containing its
actual lifted component. The own wall/cyclic contradiction is proved. -/
theorem original_carrier_subset_interior (C : Set ℍ) (hcC : IsClosed C)
    (hC : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (hPC : CarrierHull.liftedPathCarrier B s z ⊆ C) :
    CarrierHull.liftedPathCarrier B s z ⊆ interior C := by
  intro x hx
  by_contra hn
  have hf : x ∈ frontier C := by rw [hcC.frontier_eq]; exact ⟨hPC hx, hn⟩
  rw [← boundaryWall_union C hgeo] at hf
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hf
  exact Set.disjoint_left.mp (original_carrier_avoids_wall B hc l s z hz N hN hNon C hC o ho i hPC) hx hxi

end WP.V5.Stage1.CarrierInterior
