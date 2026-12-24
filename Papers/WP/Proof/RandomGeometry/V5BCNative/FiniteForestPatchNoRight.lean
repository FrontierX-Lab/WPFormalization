import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestIncomingDiagram
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPatchRotationGeometry

/-! A nonright physical angular code also has nonright angles in its
actual marked patch at any one of its chart orientations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

theorem forestPatch_noRight_of_reroot (d : FiniteForestSeed) (k : ℕ)
    (hn : noRightCubicAngles (forestRerootTree d k)) :
    noRightCubicAngles ⟨d.1.shape,d.2.1.1⟩ := by
  intro i
  let A := fullForestTree d
  let B := forestRerootTree d k
  let P : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
  let E := (vertexIndexEquiv A).trans (fullForestVertexEquiv d)
  let v := E.symm (.inl (.inl i))
  let r := fullForestRotation d (vertexIndexEquiv A v)
  let ab := cubicAngles P.1 P.2 i
  have hAll (j : Fin 3) : triangleOpposite ab j ≠ Real.pi / 2 := by
    obtain ⟨p,hp⟩ := (((finRotate 3).symm.surjective).iterate r.val) j
    have h := fullForest_indexedOpposite d v p
    change forestOpposite d (E v) (turnSide r p) = vertexOpposite A.1 A.2 v p at h
    have hv : E v = .inl (.inl i) := E.apply_symm_apply _
    rw [hv] at h
    have hp' : turnSide r p = j := hp
    rw [hp'] at h
    have hAngle : forestOpposite d (.inl (.inl i)) j = triangleOpposite ab j := by
      unfold forestOpposite
      change (vertexAngles (.inl P)
        (vertexIndexEquiv P (vertexPartitionEquiv P.1 (.inl i)))).elim 0 _ = _
      rw [actual_vertexAngles_cubic]
      rfl
    have hR : vertexOpposite B.1 B.2 (afterLeafSuccessorsVertices A.1 k v)
        (afterLeafSuccessorsPorts A.1 k v p) = vertexOpposite A.1 A.2 v p :=
      afterLeafSuccessors_indexedOpposite A.1 A.2 k v p
    rw [← hAngle,h,← hR]
    exact vertexOpposite_ne_half B.1 B.2 hn _ _
  refine ⟨hAll 1,hAll 2,?_⟩
  have h0 : Real.pi - ab.1 - ab.2 ≠ Real.pi / 2 := hAll 0
  exact fun he => h0 (by linarith)

end WP.V5.Brownian.BC.FiniteForestCoding
