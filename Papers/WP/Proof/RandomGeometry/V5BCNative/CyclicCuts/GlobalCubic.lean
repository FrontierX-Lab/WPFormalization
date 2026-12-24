import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.AngleTransport

/-! Global compatibility of the SAME actual cubic vertices, angles and
nonobtuse side tests. Paired-edge incidence and full cut-cell compatibility
are not substituted by a source field. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def actualCubicVertex (t : FiniteTree) (i : CubicIndex t.1) : Vertex (.inl t) :=
  vertexIndexEquiv t (vertexPartitionEquiv t.1 (Sum.inl i))

theorem successorGeometricVertex_cubic (t : FiniteTree) (i : CubicIndex t.1) :
    successorGeometricVertexEquiv t (actualCubicVertex t i) =
      actualCubicVertex (successorFiniteTree t) (successorCubicEquiv t.1 i) := by
  change successorGeometricVertexEquiv t
    (vertexIndexEquiv t (vertexPartitionEquiv t.1 (Sum.inl i))) = _
  calc
    _ = vertexIndexEquiv (successorFiniteTree t)
        (successorVertexIndexEquiv t.1 (vertexPartitionEquiv t.1 (Sum.inl i))) :=
      congrArg (fun idx : VertexIndex t.1 =>
        vertexIndexEquiv (successorFiniteTree t) (successorVertexIndexEquiv t.1 idx))
          ((vertexIndexEquiv t).symm_apply_apply (vertexPartitionEquiv t.1 (Sum.inl i)))
    _ = _ := congrArg (fun z : CubicIndex t.1 ⊕ LeafIndex t.1 =>
      vertexIndexEquiv (successorFiniteTree t) (vertexPartitionEquiv (successorShape t.1)
        ((Equiv.sumCongr (successorCubicEquiv t.1) (successorLeafEquiv t.1)) z)))
          ((vertexPartitionEquiv t.1).symm_apply_apply (Sum.inl i))

theorem successorPort_cubic (s : Shape) (i : CubicIndex s) :
    successorPortEquiv s (vertexPartitionEquiv s (Sum.inl i)) =
      if leftSpineCubic s i then (finRotate 3).symm else Equiv.refl _ := by
  simp only [successorPortEquiv,vertexOnReversedPath,Equiv.symm_apply_apply,Sum.elim_inl]

theorem successor_headNonobtuse (s : Shape) (θ : ℝ) (x : Coordinates s)
    (hx : StrictAdmissible θ s x) (i : CubicIndex s) (j : Fin 3) :
    headNonobtuse (cubicAngles (successorShape s) (successorCoordinates s x) (successorCubicEquiv s i))
      (successorPortEquiv s (vertexPartitionEquiv s (Sum.inl i)) j) ↔
        headNonobtuse (cubicAngles s x i) j := by
  rw [successor_cubicAngles,successorPort_cubic]
  cases hflag : leftSpineCubic s i with
  | false => simp [hflag]
  | true =>
    simp only [hflag,↓reduceIte]
    have h := rotateAngles_Nonobtuse_cycle (cubicAngles s x i)
      (strict_cubicAngles_positive s θ x hx i) ((finRotate 3).symm j)
    have hidx : ((finRotate 3).symm j)+1 = j := by
      simpa only [finRotate_apply] using (finRotate 3).apply_symm_apply j
    simpa only [hidx] using h

theorem actual_successor_cubic_NonobtuseHalf (t : FiniteTree) (θ : ℝ)
    (ht : StrictAdmissible θ t.1 t.2) (i : CubicIndex t.1) (j : Fin 3) :
    NonobtuseHalf (.inl (successorFiniteTree t))
      (successorGeometricVertexEquiv t (actualCubicVertex t i))
      (successorPortEquiv t.1 (vertexPartitionEquiv t.1 (Sum.inl i)) j) ↔
        NonobtuseHalf (.inl t) (actualCubicVertex t i) j := by
  rw [successorGeometricVertex_cubic]
  have hnew := actual_NonobtuseHalf_head (.inl (successorFiniteTree t))
    (actualCubicVertex (successorFiniteTree t) (successorCubicEquiv t.1 i)) _
    (actual_vertexAngles_cubic (successorFiniteTree t) (successorCubicEquiv t.1 i))
    (successorPortEquiv t.1 (vertexPartitionEquiv t.1 (Sum.inl i)) j)
  have hold := actual_NonobtuseHalf_head (.inl t) (actualCubicVertex t i) _
    (actual_vertexAngles_cubic t i) j
  exact hnew.trans ((successor_headNonobtuse t.1 θ t.2 ht i j).trans hold.symm)

end WP.V5.Brownian.BC.CyclicReroot
