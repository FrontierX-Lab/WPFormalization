import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarSeries
import Papers.WP.Proof.RandomGeometry.PrimitiveCoefficientRatio
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusWindow
import Common.Checkpoint.Checked

/-! Kernel replay of the mathematical declarations from the v5 pruning checkpoint.

WP.V5.EndpointCuts.qAncestryCoefficientSum
WP.V5.EndpointCuts.qAncestryNumericalBound_le
WP.V5.EndpointCuts.qAncestryCoefficientSum_le
WP.V5.EndpointCuts.qAncestryNumericalBound
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
-- Replay checks multiple declarations in this command.
set_option maxRecDepth 20000 in
run_cmd liftTermElabM <| WP.CheckpointRecovery.replay (include_str "PruningDepthCoefficients.checkpoint.json")

run_cmd do
  modifyEnv fun env =>
    let env := Lean.addNoncomputable env `WP.V5.EndpointCuts.qAncestryCoefficientSum
    Lean.addNoncomputable env `WP.V5.EndpointCuts.qAncestryNumericalBound
