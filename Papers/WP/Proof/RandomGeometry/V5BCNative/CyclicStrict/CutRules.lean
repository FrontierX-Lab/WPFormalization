import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.PatchCutDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.HeadCut

/-! The literal cut/interior clauses of BlobPatchCell commute with the
already fixed actual finite graph, physical vertex embedding and port maps.
The incoming strict root bound is deliberately separate. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem blobPatchCell_iff_rules (p : PatchShape) (x : Coordinates p.shape) :
    BlobPatchCell p x ↔ StrictAdmissible (patchIncomingType p) p.shape x ∧
      0 < associatedCount p ∧ PatchCutRules p x := Iff.rfl

theorem indexed_successor_CutPair (t : FiniteTree) (θ : ℝ) (ht : StrictAdmissible θ t.1 t.2)
    (v w : VertexIndex t.1) (j k : Fin 3) :
    CutPair (.inl (successorFiniteTree t))
      (vertexIndexEquiv (successorFiniteTree t) (successorVertexIndexEquiv t.1 v)) (successorPortEquiv t.1 v j)
      (vertexIndexEquiv (successorFiniteTree t) (successorVertexIndexEquiv t.1 w)) (successorPortEquiv t.1 w k) ↔
      CutPair (.inl t) (vertexIndexEquiv t v) j (vertexIndexEquiv t w) k := by
  simpa only [successorGeometricVertex_indexed,Equiv.symm_apply_apply] using
    actual_successor_CutPair t θ ht (vertexIndexEquiv t v) j (vertexIndexEquiv t w) k

theorem geometric_indexed_successor_Paired (t : FiniteTree)
    (v w : VertexIndex t.1) (j k : Fin 3) :
    Paired (.inl (successorFiniteTree t))
      (vertexIndexEquiv (successorFiniteTree t) (successorVertexIndexEquiv t.1 v)) (successorPortEquiv t.1 v j)
      (vertexIndexEquiv (successorFiniteTree t) (successorVertexIndexEquiv t.1 w)) (successorPortEquiv t.1 w k) ↔
      Paired (.inl t) (vertexIndexEquiv t v) j (vertexIndexEquiv t w) k := by
  simpa only [successorGeometricVertex_indexed,Equiv.symm_apply_apply] using
    actual_successor_Paired t (vertexIndexEquiv t v) j (vertexIndexEquiv t w) k

theorem successor_patchCutRules (p : PatchShape) (x : Coordinates p.shape) (θ : ℝ)
    (hx : StrictAdmissible θ p.shape x) :
    PatchCutRules (successorPatch p) (successorCoordinates p.shape x) ↔ PatchCutRules p x := by
  have hpair (v w : VertexIndex p.shape) (j k : Fin 3) :
      Paired (.inl ⟨(successorPatch p).shape,successorCoordinates p.shape x⟩)
        (vertexIndexEquiv ⟨(successorPatch p).shape,successorCoordinates p.shape x⟩ (successorVertexIndexEquiv p.shape v)) (successorPortEquiv p.shape v j)
        (vertexIndexEquiv ⟨(successorPatch p).shape,successorCoordinates p.shape x⟩ (successorVertexIndexEquiv p.shape w)) (successorPortEquiv p.shape w k) ↔
        Paired (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v) j (vertexIndexEquiv ⟨p.shape,x⟩ w) k :=
    geometric_indexed_successor_Paired ⟨p.shape,x⟩ v w j k
  have hcut (v w : VertexIndex p.shape) (j k : Fin 3) :
      CutPair (.inl ⟨(successorPatch p).shape,successorCoordinates p.shape x⟩)
        (vertexIndexEquiv ⟨(successorPatch p).shape,successorCoordinates p.shape x⟩ (successorVertexIndexEquiv p.shape v)) (successorPortEquiv p.shape v j)
        (vertexIndexEquiv ⟨(successorPatch p).shape,successorCoordinates p.shape x⟩ (successorVertexIndexEquiv p.shape w)) (successorPortEquiv p.shape w k) ↔
        CutPair (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v) j (vertexIndexEquiv ⟨p.shape,x⟩ w) k :=
    indexed_successor_CutPair ⟨p.shape,x⟩ θ hx v w j k
  constructor
  · intro h v w j k
    have hh := h (successorVertexIndexEquiv p.shape v) (successorVertexIndexEquiv p.shape w)
      (successorPortEquiv p.shape v j) (successorPortEquiv p.shape w k)
    simpa only [hpair,hcut,successor_IsInterior] using hh
  · intro h v' w' j' k'
    obtain ⟨v,rfl⟩ := (successorVertexIndexEquiv p.shape).surjective v'
    obtain ⟨w,rfl⟩ := (successorVertexIndexEquiv p.shape).surjective w'
    obtain ⟨j,rfl⟩ := (successorPortEquiv p.shape v).surjective j'
    obtain ⟨k,rfl⟩ := (successorPortEquiv p.shape w).surjective k'
    simpa only [hpair,hcut,successor_IsInterior] using h v w j k

theorem patchCutRules_headNonobtuse (l r : Shape) (red : Option (LeafIndex (.node () l r)))
    (x : Coordinates (.node () l r)) (hred : ¬ RootPortRed ⟨.node () l r,red⟩)
    (h : PatchCutRules ⟨.node () l r,red⟩ x) : headNonobtuse (firstAngles l r x) 0 := by
  let p : PatchShape := ⟨.node () l r,red⟩
  let t : FiniteTree := ⟨p.shape,x⟩
  have hI : IsInterior p (Sum.inr (Sum.inl ())) := isInterior_cubic p (Sum.inl ())
  have hB : ¬ IsInterior p (Sum.inl ()) := by
    intro hi
    exact hred ((isInterior_leaf_iff p (Sum.inl ())).mp hi)
  have hp : Paired (.inl t) (vertexIndexEquiv t (Sum.inl ())) 0
      (vertexIndexEquiv t (Sum.inr (Sum.inl ()))) 0 := by
    apply (actual_Paired_indexed t _ _ _ _).mpr
    exact Or.inl ((indexedDirected_incoming (.node () l r) () 0 (Sum.inl ()) 0).mpr ⟨rfl,rfl,rfl⟩)
  have hc := (h (Sum.inl ()) (Sum.inr (Sum.inl ())) 0 0 hp).2.2 ⟨hB,hI⟩
  have hang : vertexAngles (.inl t) (vertexIndexEquiv t (Sum.inr (Sum.inl ()))) =
      some (firstAngles l r x) := by
    have hh := actual_vertexAngles_cubic ⟨.node () l r,x⟩ (Sum.inl ())
    rw [vertexPartition_cubic (.node () l r) (Sum.inl ())] at hh
    exact hh
  exact (actual_NonobtuseHalf_head (.inl t) _ _ hang 0).mp hc.2.2

end WP.V5.Brownian.BC.CyclicReroot
