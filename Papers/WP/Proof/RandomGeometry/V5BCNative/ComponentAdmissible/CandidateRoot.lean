import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPatch.RootHeadDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchCells
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The exact pi/2 face is null in the SAME native angle cells. Removing this
face makes the head candidate strictly admissible at its actual red/black
incoming-port type. PatchCutRules and global marked-law equality are separate. -/
noncomputable section
open _root_.Classical MeasureTheory Set
namespace WP.V5.Brownian.BC.ComponentAdmissible
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch

theorem candidate_RootPortRed (c : CroppedTree) (incomingRed : Bool) :
    RootPortRed (candidatePatch c incomingRed) ↔ incomingRed=true := by
  cases incomingRed with
  | false => cases he : firstRed c <;> simp [RootPortRed,candidatePatch,he]
  | true => simp [RootPortRed,candidatePatch]


end WP.V5.Brownian.BC.ComponentAdmissible
