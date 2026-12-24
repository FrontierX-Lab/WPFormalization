import Papers.WP.Proof.Critical.ActualClusterChambers.NeighborhoodPI1
import Papers.WP.Proof.External.CWLocalPathConnected
import Mathlib.Topology.Connected.LocallyPathConnected

noncomputable section
universe u v
namespace WP.V5.Stage1.RNRegion
open Set WP.Critical.ShortConfiguration
open WP.External.ShortRegularNeighborhoodGeometry
variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u,v} X)
  (D : NeighborhoodData N)

/-- The actual relative deformation gives a path from EVERY RN point,
including its physical frontier, to the graph, in the same RN region. -/
def pathToGraph (p : D.region) : Path p (ActiveChambers.neighborhoodInclusion N D (D.retract p)) :=
  let H := D.deformation.some
  { toFun t := H (t, p)
    continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
    source' := H.apply_zero p
    target' := H.apply_one p }

/-- A true path-connected graph makes its actual RN region path connected;
there is no region-connectedness or manifold field premise. -/
theorem region_pathConnected_of_graph [PathConnectedSpace N.support] : PathConnectedSpace D.region := by
  have hne : Nonempty D.region :=
    (inferInstance : Nonempty N.support).map (ActiveChambers.neighborhoodInclusion N D)
  refine ⟨hne, fun p q => ?_⟩
  let h := (PathConnectedSpace.somePath (D.retract p) (D.retract q)).map
    (ActiveChambers.neighborhoodInclusion N D).continuous
  exact ⟨(pathToGraph N D p).trans (h.trans (pathToGraph N D q).symm)⟩

/-- The actual finite network's already constructed CW model and normal
preconnectedness supply path connectedness, using only the registered
ordinary CW local-path-connectedness theorem. -/
theorem network_pathConnected (M : EmbeddedNetwork.{u,0} X)
    [PreconnectedSpace M.support] (p : M.support) : PathConnectedSpace M.support := by
  let : Nonempty M.support := ⟨p⟩
  let : ConnectedSpace M.support := { isPreconnected_univ := isPreconnected_univ, toNonempty := ⟨p⟩ }
  let : LocallyPathConnectedSpace M.support :=
    CarrierComponents.Classical.cw_locallyPathConnected M.support (networkCW M)
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- Original normal finite-network inputs suffice for path connectedness
of the whole actual RN region, with no desired topology supplied. -/
theorem region_pathConnected (M : EmbeddedNetwork.{u,0} X)
    [PreconnectedSpace M.support] (E : NeighborhoodData M) (p : M.support) :
    PathConnectedSpace E.region := by
  let := network_pathConnected M p
  exact region_pathConnected_of_graph M E

end WP.V5.Stage1.RNRegion
