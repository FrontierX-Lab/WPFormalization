import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGraph
import Common.Checkpoint.Checked

/-! Kernel replay of the mathematical declarations from the v5 pruning checkpoint.

WP.Spectral.RelativeGeodesic.cutComponent_connectedWithin
WP.Spectral.RelativeGeodesic.cutComponent_subset
WP.Spectral.RelativeGeodesic.sum_component_boundary
WP.Spectral.RelativeGeodesic.cutGraphOn
WP.Spectral.RelativeGeodesic.sum_component_mass
WP.Spectral.RelativeGeodesic.cutComponent
WP.Spectral.RelativeGeodesic.cutComponent_nonempty
WP.Spectral.RelativeGeodesic.sum_component_mass.match_1_4
WP.Spectral.RelativeGeodesic.vertexMass
WP.Spectral.RelativeGeodesic.exists_component_ratio_le
WP.Spectral.RelativeGeodesic.boundaryLength
WP.Spectral.RelativeGeodesic.mem_cutComponent.match_1_3
WP.Spectral.RelativeGeodesic.componentFintype
WP.Spectral.RelativeGeodesic.cutComponent.eq_1
WP.Spectral.RelativeGeodesic.endpoints_of_crossing_component
WP.Spectral.RelativeGeodesic.mem_cutComponent
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
-- Replay checks multiple declarations in this command.
set_option maxRecDepth 20000 in
run_cmd liftTermElabM <| WP.CheckpointRecovery.replay (include_str "RelativeGeodesicGraph.checkpoint.json")
