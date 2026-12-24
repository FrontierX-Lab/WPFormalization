import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.GluedGraph

/-! Actual finite Paired and CutPair transport under the SAME native
coordinate/vertex/side map. All graph compatibility is proved, not supplied
as a Source field. Strict incoming-root cell transport remains separate. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem indexed_successor_Paired (s : Shape) (v : VertexIndex s) (j : Fin 3)
    (w : VertexIndex s) (k : Fin 3) :
    indexedPaired (successorShape s) (successorVertexIndexEquiv s v) (successorPortEquiv s v j)
      (successorVertexIndexEquiv s w) (successorPortEquiv s w k) ↔ indexedPaired s v j w k := by
  have hv : swingNodeEquiv s .nil (Equiv.sumComm Unit (NodeIndex s) v) = successorVertexIndexEquiv s v :=
    congrArg (fun e : VertexIndex s ≃ VertexIndex (successorShape s) => e v) (recursiveVertex_eq_fixed s)
  have hw : swingNodeEquiv s .nil (Equiv.sumComm Unit (NodeIndex s) w) = successorVertexIndexEquiv s w :=
    congrArg (fun e : VertexIndex s ≃ VertexIndex (successorShape s) => e w) (recursiveVertex_eq_fixed s)
  have hj := congrArg (fun e : Equiv.Perm (Fin 3) => e j) (recursivePort_eq_fixed s v)
  have hk := congrArg (fun e : Equiv.Perm (Fin 3) => e k) (recursivePort_eq_fixed s w)
  have h := (swingNode_indexedPaired s .nil (Equiv.sumComm Unit (NodeIndex s) v) j
    (Equiv.sumComm Unit (NodeIndex s) w) k).trans (initial_gluedPaired s v j w k)
  simpa only [hv,hw,hj,hk,successorShape] using h

theorem successorGeometricVertex_indexed (t : FiniteTree) (v : VertexIndex t.1) :
    successorGeometricVertexEquiv t (vertexIndexEquiv t v) =
      vertexIndexEquiv (successorFiniteTree t) (successorVertexIndexEquiv t.1 v) :=
  congrArg (fun idx : VertexIndex t.1 =>
    vertexIndexEquiv (successorFiniteTree t) (successorVertexIndexEquiv t.1 idx))
      ((vertexIndexEquiv t).symm_apply_apply v)

theorem actual_successor_Paired (t : FiniteTree) (v : Vertex (.inl t)) (j : Fin 3)
    (w : Vertex (.inl t)) (k : Fin 3) :
    Paired (.inl (successorFiniteTree t))
      (successorGeometricVertexEquiv t v) (successorPortEquiv t.1 ((vertexIndexEquiv t).symm v) j)
      (successorGeometricVertexEquiv t w) (successorPortEquiv t.1 ((vertexIndexEquiv t).symm w) k) ↔
        Paired (.inl t) v j w k := by
  obtain ⟨v,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨w,rfl⟩ := (vertexIndexEquiv t).surjective w
  rw [successorGeometricVertex_indexed,successorGeometricVertex_indexed]
  have hnew := actual_Paired_indexed (successorFiniteTree t) (successorVertexIndexEquiv t.1 v)
    (successorPortEquiv t.1 v j) (successorVertexIndexEquiv t.1 w) (successorPortEquiv t.1 w k)
  have hold := actual_Paired_indexed t v j w k
  simpa only [Equiv.symm_apply_apply] using
    hnew.trans ((indexed_successor_Paired t.1 v j w k).trans hold.symm)

theorem actual_successor_CutPair (t : FiniteTree) (θ : ℝ) (ht : StrictAdmissible θ t.1 t.2)
    (v : Vertex (.inl t)) (j : Fin 3) (w : Vertex (.inl t)) (k : Fin 3) :
    CutPair (.inl (successorFiniteTree t))
      (successorGeometricVertexEquiv t v) (successorPortEquiv t.1 ((vertexIndexEquiv t).symm v) j)
      (successorGeometricVertexEquiv t w) (successorPortEquiv t.1 ((vertexIndexEquiv t).symm w) k) ↔
        CutPair (.inl t) v j w k := by
  unfold CutPair
  exact and_congr (actual_successor_Paired t v j w k)
    (and_congr (actual_successor_NonobtuseHalf t θ ht v j) (actual_successor_NonobtuseHalf t θ ht w k))

end WP.V5.Brownian.BC.CyclicReroot
