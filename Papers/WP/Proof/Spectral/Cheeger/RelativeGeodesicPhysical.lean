import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRegions
import Papers.WP.Proof.Critical.SupercriticalEndpoint.CapFillBack
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicReduction
import Common.Checkpoint.Checked

/-! Kernel replay of the mathematical declarations from the v5 pruning checkpoint.

WP.Spectral.RelativeGeodesic.crossingFamily_complement
WP.Spectral.RelativeGeodesic.block_inter_eq_crossingTrace
WP.Spectral.RelativeGeodesic.physical_common_boundary_of_connected_blocks.match_1_3
WP.Spectral.RelativeGeodesic.crossingTrace
WP.Spectral.RelativeGeodesic.coarsenedSide_eq_compl_block
WP.Spectral.RelativeGeodesic.crossingFamily
WP.Spectral.RelativeGeodesic.crossingFamily_length
WP.Spectral.RelativeGeodesic.isOpen_coarsenedSide
WP.Spectral.RelativeGeodesic.closure_coarsenedSide
WP.Spectral.RelativeGeodesic.physical_common_boundary_of_connected_blocks.match_1_1
WP.Spectral.RelativeGeodesic.coarsenedSide
WP.Spectral.RelativeGeodesic.crossingTrace.eq_1
WP.Spectral.RelativeGeodesic.isConnected_coarsenedSide
WP.Spectral.RelativeGeodesic.coarsenedSide.eq_1
WP.Spectral.RelativeGeodesic.physical_common_boundary_of_connected_blocks
WP.Spectral.RelativeGeodesic.crossingFamily_injective
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
-- Replay checks multiple declarations in this command.
set_option maxRecDepth 20000 in
run_cmd liftTermElabM <| WP.CheckpointRecovery.replay (include_str "RelativeGeodesicPhysical.checkpoint.json")
