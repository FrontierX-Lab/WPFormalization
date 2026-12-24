import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthSkeleton
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthNormalization
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.PhysicalBoundary
import Common.Checkpoint.Checked

/-! Kernel replay of the mathematical declarations from the v5 pruning checkpoint.

WP.V5.EndpointCuts.qAncestryCuspNumbers
WP.V5.EndpointCuts.qAncestryCuspNumbers.eq_1
WP.V5.EndpointCuts.qAncestry_class_zero_prefactor_upper
WP.V5.EndpointCuts.qAncestryPlanarVertices.eq_1
WP.V5.EndpointCuts.qAncestryPlanarVertices
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
-- Replay checks multiple declarations in this command.
set_option maxRecDepth 20000 in
run_cmd liftTermElabM <| WP.CheckpointRecovery.replay (include_str "PruningDepthOrbit.checkpoint.json")

attribute [backward_defeq] WP.V5.EndpointCuts.qAncestryCuspNumbers.eq_1
attribute [backward_defeq] WP.V5.EndpointCuts.qAncestryPlanarVertices.eq_1
