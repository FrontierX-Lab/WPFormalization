import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadForest.FullPorts

noncomputable section
namespace WP.V5.Brownian.BC.HeadForest
open WP.V5.Brownian.BC.Geometry Common VertexRoot ComponentPruning ComponentPatch
def fullBlackDescendant (c : CroppedTree) (b : Bool) : IncomingBlack b⊕BlackIndex c → AngleTree :=
  Sum.elim (fun _ => .nil) (blackDescendant c)

end WP.V5.Brownian.BC.HeadForest
