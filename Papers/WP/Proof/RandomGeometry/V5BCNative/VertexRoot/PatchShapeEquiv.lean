import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchIndices

noncomputable section
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

def patchShapeEquiv : PatchShape ≃ (Σ s : Shape, Option (LeafIndex s)) where
  toFun p := ⟨p.shape,p.redLeaf⟩
  invFun p := ⟨p.1,p.2⟩
  left_inv := by intro p; cases p; rfl
  right_inv := by intro p; cases p; rfl

end WP.V5.Brownian.BC.VertexRoot
