import Papers.WP.Proof.Combinatorics.RootedClasses.Kernel
import Common.Checkpoint.Checked

/-! Kernel replay of the mathematical declarations from the v5 pruning checkpoint.

WP.V5.EndpointCuts.qAncestrySkeleton_connected
WP.V5.EndpointCuts.qAncestrySkeleton_degree
WP.V5.EndpointCuts.qAncestrySkeleton
WP.V5.EndpointCuts.qAncestrySkeleton.eq_1
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
-- Replay checks multiple declarations in this command.
set_option maxRecDepth 20000 in
run_cmd liftTermElabM <| WP.CheckpointRecovery.replay (include_str "PruningDepthSkeleton.checkpoint.json")

attribute [backward_defeq] WP.V5.EndpointCuts.qAncestrySkeleton.eq_1
