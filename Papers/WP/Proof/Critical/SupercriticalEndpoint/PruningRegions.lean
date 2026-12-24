import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRoot
import Papers.WP.Proof.Critical.ShortConfigurationRecordingRegionIdentification
import Common.Checkpoint.Checked

/-! Kernel replay of the mathematical declarations from the v5 pruning checkpoint.

WP.V5.EndpointCuts.pruningBlock.eq_1
WP.V5.EndpointCuts.pruningBlock_side_inter
WP.V5.EndpointCuts.PruningRootEdge
WP.V5.EndpointCuts.pruningBlock_mono
WP.V5.EndpointCuts.pruningPieceInterior
WP.V5.EndpointCuts.mem_pruningPiece_frontier
WP.V5.EndpointCuts.pruningBlock_subset_internal_cutComplement
WP.External.ShortFillingGeometry.cutComplement.eq_1
WP.V5.EndpointCuts.isConnected_pruningBlock_sdiff
WP.V5.EndpointCuts.isClosed_pruningBlock
WP.V5.EndpointCuts.pruningPieceInterior.eq_1
WP.V5.EndpointCuts.pruningTrace
WP.V5.EndpointCuts.pruningBlock
WP.V5.EndpointCuts.pruningBlock_univ
WP.V5.EndpointCuts.closure_pruningBlock_sdiff
WP.V5.EndpointCuts.mem_pruningBlock_inter
WP.V5.EndpointCuts.pruningBlock_attachment
WP.V5.EndpointCuts.pruningBlock_side_eq_single_cut_piece
WP.V5.EndpointCuts.mem_pruningBlock
WP.V5.EndpointCuts.pruning_root_caps_disjoint
WP.V5.EndpointCuts.pruningBlock_compl_union
WP.V5.EndpointCuts.isConnected_pruningBlock
WP.V5.EndpointCuts.pruning_root_caps_cover
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
-- Replay checks multiple declarations in this command.
set_option maxRecDepth 20000 in
run_cmd liftTermElabM <| WP.CheckpointRecovery.replay (include_str "PruningRegions.checkpoint.json")

attribute [reducible] WP.V5.EndpointCuts.PruningRootEdge
attribute [backward_defeq] WP.V5.EndpointCuts.pruningBlock.eq_1
attribute [backward_defeq] WP.V5.EndpointCuts.pruningPieceInterior.eq_1
attribute [backward_defeq] WP.External.ShortFillingGeometry.cutComplement.eq_1
