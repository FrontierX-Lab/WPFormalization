import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPatch.Patch

/-! Original head-component candidate. The implicit incoming leaf is marked
red exactly when its SAME actual root edge is not cut. This proves the local
root-edge decision and same-blob implication; full range equality with the
original quotient blob and the global marked law remain separate work. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentPatch
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning

def rootHeadIncomingRed (t : AngleTree) : Bool := decide (¬incomingNonobtuse t)
def rootHeadPatch (t : AngleTree) : PatchShape := candidatePatch (crop t) (rootHeadIncomingRed t)
def rootHeadAngles (t : AngleTree) : Coordinates (rootHeadPatch t).shape :=
  candidateAngles (crop t) (rootHeadIncomingRed t)

end WP.V5.Brownian.BC.ComponentPatch
