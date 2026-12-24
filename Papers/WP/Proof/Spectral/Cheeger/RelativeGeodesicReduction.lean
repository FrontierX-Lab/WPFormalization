import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGraph
import Common.Checkpoint.Checked

/-! Kernel replay of the mathematical declarations from the v5 pruning checkpoint.

WP.Spectral.RelativeGeodesic.partition_bound_of_connected_cuts
WP.Spectral.RelativeGeodesic.vertexMass.eq_1
WP.Spectral.RelativeGeodesic.connected_cut_ratio_le
WP.Spectral.RelativeGeodesic.outside_component_has_connected_complement
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
-- Replay checks multiple declarations in this command.
set_option maxRecDepth 20000 in
run_cmd liftTermElabM <| WP.CheckpointRecovery.replay (include_str "RelativeGeodesicReduction.checkpoint.json")
