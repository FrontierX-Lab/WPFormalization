import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestFinalGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCodingProposal.Target

/-! The selected original vertex and its original corner are read back in
the strict code of the complete finite forest. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal FiniteAnySideBaseProposal
open FiniteUniformRootMark FiniteForestCodingProposal
open WP.V5.Brownian.BC.Geometry

private theorem fullForestRotation_interior (d : FiniteForestSeed) (i : InteriorIndex d.1) :
    fullForestRotation d ((fullForestVertexEquiv d).symm (.inl i)) = 0 := by
  let v := (fullForestVertexEquiv d).symm (.inl i)
  have he : forestHalfVertexEquiv d (fullForestHalfIndex d v) = .inl i :=
    (fullForestVertexEquiv d).apply_symm_apply _
  have h := (forestHalfVertexEquiv d).injective
    (he.trans ((forestHalfVertexEquiv_patch d (interiorEmbedding d.1 i)).trans
      (forestLiftPatchVertex_interior d i)).symm)
  change fullForestRotation d v = 0
  unfold fullForestRotation fullForestRotated
  rw [h]
  cases i with
  | inl c =>
    change (if swingGraftRotation _ _ (forestPatchHalfIndex d
      (vertexPartitionEquiv d.1.shape (.inl c))) then 2 else 0) = _
    rw [vertexPartition_cubic]
    rfl
  | inr r =>
    let l := redPieceLeaf d.1 r
    change (if swingGraftRotation _ _ (forestPatchHalfIndex d
      (vertexPartitionEquiv d.1.shape (.inr l))) then 2 else 0) = _
    rw [vertexPartition_leaf]
    cases hl : l with
    | inl u =>
      cases u
      have hRed : d.1.redLeaf = some (.inl ()) := (actualRedPiece_slot d.1 r).trans (congrArg some hl)
      have hB : forestUpTree d = finiteEmptyTree := forestSlotTree_red d (.inl ()) hRed
      change (if leftSpineNode (forestUpTree d).1 (nodeRootIndex (forestUpTree d).1)
        then 2 else 0) = _
      rw [hB]
      rfl
    | inr i => rfl

private theorem finite_index_leaf (t : FiniteTree) (i : Index t.1) :
    IsLeaf (.inl t) (indexEquiv t i) ↔ indexDegree i = 1 := by
  cases i with
  | inl c =>
    change (vertexAngles (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (.inl c))) =
      none) ↔ 3 = 1
    rw [actual_vertexAngles_cubic]
    simp
  | inr r =>
    change (vertexAngles (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (.inr r))) =
      none) ↔ 1 = 1
    rw [actual_vertexAngles_leaf]
    simp

private theorem forest_interior_leaf (d : FiniteForestSeed) (i : InteriorIndex d.1) :
    forestLeaf d (.inl i) ↔ interiorDegree d.1 i = 1 := by
  let A : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
  cases i with
  | inl c =>
    change (vertexAngles (.inl A) (vertexIndexEquiv A (vertexPartitionEquiv A.1 (.inl c))) = none) ↔ 3 = 1
    rw [actual_vertexAngles_cubic]
    simp
  | inr r =>
    change (vertexAngles (.inl A) (vertexIndexEquiv A (vertexPartitionEquiv A.1
      (.inr (redPieceLeaf d.1 r)))) = none) ↔ 1 = 1
    rw [actual_vertexAngles_leaf]
    simp

private theorem forest_leaf_count (d : FiniteForestSeed) :
    forestLeafCount d = (fullForestTree d).1.numLeaves + 1 := by
  let T := fullForestTree d
  let e := Equiv.subtypeEquiv (fullForestVertexEquiv d) (fullForestLeaf d)
  rw [forestLeafCount_eq_card_actual, ← Nat.card_congr e, ← Nat.card_congr (actualLeafIndexEquiv T)]
  exact leafIndex_card T.1

/-- Construct the deterministic exact marked code of the literal forest,
with every physical vertex, side and lambda and the original selected
vertex and corner. -/
theorem finite_forest_base_coding_native : PriorFiniteForestBaseCodingTarget := by
  intro d hc hChild
  let T := fullForestTree d
  let e := fullForestVertexEquiv d
  let i := d.2.1.2.1
  let v := e.symm (.inl i)
  let m := (indexEquiv T).symm v
  have hv : indexEquiv T m = v := (indexEquiv T).apply_symm_apply v
  have he : e v = .inl i := e.apply_symm_apply _
  have hLeaf : indexDegree m = 1 ↔ interiorDegree d.1 i = 1 := by
    rw [← finite_index_leaf,← forest_interior_leaf, hv]
    rw [fullForestLeaf]
    change forestLeaf d (e v) ↔ _
    rw [he]
  have hDeg : indexDegree m = interiorDegree d.1 i := by
    have hm : indexDegree m = 1 ∨ indexDegree m = 3 := by
      rcases m with c | r <;> simp [indexDegree]
    have hi : interiorDegree d.1 i = 1 ∨ interiorDegree d.1 i = 3 := by
      rcases i with c | r <;> simp [interiorDegree]
    omega
  let q : MarkedCode := ⟨T.1,T.2,m,
    ⟨d.2.1.2.2.1.val,by rw [hDeg]; exact d.2.1.2.2.1.isLt⟩,d.2.1.2.2.2⟩
  have hqV : finiteMarkedVertex q = v := hv
  have hqj : finiteMarkedPort q = forestMarkedPort d := Fin.ext rfl
  have hRot : fullForestRotation d v = 0 := fullForestRotation_interior d i
  obtain ⟨a,ha,hL⟩ := fullForestCommonGauge d hc hChild
  refine ⟨q,fullForestTree_strict d hc hChild,hc,forest_leaf_count d,e,fullForestRotation d,a,ha,
    fullForestLeaf d,fullForestPairing d hc,hL,?_,?_⟩
  · exact congrArg e hqV |>.trans he
  · rw [hqV,hRot,hqj]
    rfl

end WP.V5.Brownian.BC.FiniteForestCoding
