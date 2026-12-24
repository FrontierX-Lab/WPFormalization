import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.HeadCut
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace WP.V5.Brownian.BC.ComponentAdmissible
end WP.V5.Brownian.BC.ComponentAdmissible

/-! The literal cut/interior clauses of BlobPatchCell commute with the
already fixed actual finite graph, physical vertex embedding and port maps.
The incoming strict root bound is deliberately separate. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def PatchCutRules (p : PatchShape) (x : Coordinates p.shape) : Prop :=
  ∀ (v w : VertexIndex p.shape) (j k : Fin 3),
    Paired (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v) j
      (vertexIndexEquiv ⟨p.shape,x⟩ w) k →
    (IsInterior p v ∧ IsInterior p w →
      ¬ CutPair (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v) j
        (vertexIndexEquiv ⟨p.shape,x⟩ w) k) ∧
    (IsInterior p v ∧ ¬ IsInterior p w →
      CutPair (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v) j
        (vertexIndexEquiv ⟨p.shape,x⟩ w) k) ∧
    (¬ IsInterior p v ∧ IsInterior p w →
      CutPair (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v) j
        (vertexIndexEquiv ⟨p.shape,x⟩ w) k)


end WP.V5.Brownian.BC.CyclicReroot
