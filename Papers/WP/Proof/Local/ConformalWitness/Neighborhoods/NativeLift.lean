import Papers.WP.Proof.Local.ConformalWitness.ShortNetwork.NativeMetric
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Geometry.ActualRegularNeighborhoodTransport.Inverse

/-! A native isometry of the literal quotients, without an unrealized C3
specification. This uses only the already proved original metric formula. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.Neighborhoods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Task2.CriticalMoving.Joint
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.NeighborhoodTransport

/-- The same existing representative equivalence is an isometry for the
actual original quotientDistance, with no area or C3 premise. -/
def nativeLiftIsometry (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] :
    letI := nativeMetric Gamma
    SLQuotient Gamma l ≃ᵢ OrbitSurface Gamma := by
  letI := nativeMetric Gamma
  refine ⟨liftEquiv Gamma l, Isometry.of_dist_eq fun x y => ?_⟩
  change quotientDistance Gamma (liftEquiv Gamma l x) (liftEquiv Gamma l y) = dist x y
  exact (lift_distance Gamma l x y).symm

theorem nativeLift_projection (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] (z : ℍ) :
    letI := nativeMetric Gamma
    nativeLiftIsometry Gamma l
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) = projection Gamma z := rfl

theorem nativeLift_symm_projection (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] (z : ℍ) :
    letI := nativeMetric Gamma
    (nativeLiftIsometry Gamma l).symm (projection Gamma z) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z := by
  let := nativeMetric Gamma
  apply (nativeLiftIsometry Gamma l).injective
  rw [IsometryEquiv.apply_symm_apply, nativeLift_projection]

/-- Casting the network index does not change a neighborhood's actual region. -/
theorem cast_region {X : Type} [MetricSpace X] {N M : EmbeddedNetwork.{0,0} X}
    (h : N = M) (D : NeighborhoodData N) :
    ((h ▸ D) : NeighborhoodData M).region = D.region := by
  cases h
  rfl

theorem pullNeighborhood_region {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (N : EmbeddedNetwork.{0,0} X) (D : NeighborhoodData (mapNetwork e N)) :
    (pullNeighborhood e N D).region = e.symm '' D.region := by
  unfold pullNeighborhood
  exact cast_region (mapNetwork_inverse e N) (mapNeighborhood e.symm (mapNetwork e N) D)

end WP.V5.Local.ConformalWitness.Neighborhoods
