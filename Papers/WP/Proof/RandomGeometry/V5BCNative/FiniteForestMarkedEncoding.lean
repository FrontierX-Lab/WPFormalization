import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestFinalGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteMarkedCycleGeometry

/-! The deterministic marked forest coding on the complete actual
carrier. Its marked triangle index is computed from the shapes and the
original marked interior vertex. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring CyclicReroot FiniteAnySidePriorProposal
open FiniteUniformRootMark FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry

def assembledForestShape (p : PatchShape) (s : LeafIndex p.shape → Shape) : Shape :=
  swingLeft (s (.inl ())) (graftLeafShapes p.shape (fun i => s (.inr i)))

private def forestSideIndex (p : PatchShape) (s : LeafIndex p.shape → Shape) :
    VertexIndex p.shape → NodeIndex (s (.inl ())) ⊕ NodeIndex
      (graftLeafShapes p.shape (fun i => s (.inr i)))
  | .inl _ => .inl (nodeRootIndex (s (.inl ())))
  | .inr j => .inr ((graftNodeIndexEquiv p.shape (fun i => s (.inr i))).symm
      (graftSkeletonNode p.shape (fun i => s (.inr i)) j))

def assembledForestIndex (p : PatchShape) (s : LeafIndex p.shape → Shape) (i : InteriorIndex p) :
    Index (assembledForestShape p s) :=
  (vertexPartitionEquiv (assembledForestShape p s)).symm
    (swingNodeEquiv (s (.inl ())) (graftLeafShapes p.shape (fun i => s (.inr i)))
      (forestSideIndex p s (interiorEmbedding p i)))

theorem assembledForestIndex_vertex (d : FiniteForestSeed) (i : InteriorIndex d.1) :
    fullForestVertexEquiv d (indexEquiv (fullForestTree d)
      (assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) i)) = .inl i := by
  let T := fullForestTree d
  let z := forestPatchHalfIndex d (interiorEmbedding d.1 i)
  let S := swingNodeEquiv (forestUpTree d).1 (forestDownTree d).1
  let E := fullForestVertexEquiv d
  have hz : forestSideIndex d.1 (fun j => (forestSlotTree d j).1)
      (interiorEmbedding d.1 i) = z := by
    unfold z
    cases interiorEmbedding d.1 i <;> rfl
  have hRaw : assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) i =
      (vertexPartitionEquiv T.1).symm (S z) := by
    unfold assembledForestIndex
    exact congrArg (fun u : ForestHalfIndex d => (vertexPartitionEquiv T.1).symm (S u)) hz
  have hV : indexEquiv T (assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) i)
      = vertexIndexEquiv T (S z) := by
    rw [hRaw]
    change vertexIndexEquiv T ((vertexPartitionEquiv T.1)
      ((vertexPartitionEquiv T.1).symm (S z))) = _
    rw [Equiv.apply_symm_apply]
  change E (indexEquiv T (assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) i)) = _
  rw [hV]
  have hI : E (vertexIndexEquiv T (S z)) = forestHalfVertexEquiv d z := by
    change forestHalfVertexEquiv d
      (S.symm ((vertexIndexEquiv T).symm ((vertexIndexEquiv T) (S z)))) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [hI]
  exact (forestHalfVertexEquiv_patch d _).trans (forestLiftPatchVertex_interior d i)

theorem assembledForestIndex_degree (d : FiniteForestSeed) (i : InteriorIndex d.1) :
    indexDegree (assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) i) =
      interiorDegree d.1 i := by
  let T := fullForestTree d
  let j := assembledForestIndex d.1 (fun k => (forestSlotTree d k).1) i
  have hIndex : IsLeaf (.inl T) (indexEquiv T j) ↔ forestLeaf d (.inl i) := by
    rw [fullForestLeaf,assembledForestIndex_vertex]
  change indexDegree j = interiorDegree d.1 i
  rcases j with c | l <;> rcases i with a | a
  · rfl
  · have hA : ¬ IsLeaf (.inl T) (indexEquiv T (.inl c)) := by
      change vertexAngles (.inl T) (vertexIndexEquiv T (vertexPartitionEquiv T.1 (.inl c))) ≠ none
      rw [actual_vertexAngles_cubic]
      exact Option.some_ne_none _
    have hB : forestLeaf d (.inl (.inr a)) :=
      actual_vertexAngles_leaf ⟨d.1.shape,d.2.1.1⟩ (redPieceLeaf d.1 a)
    exact (hA (hIndex.mpr hB)).elim
  · have hA : IsLeaf (.inl T) (indexEquiv T (.inr l)) := actual_vertexAngles_leaf T l
    have hB : ¬ forestLeaf d (.inl (.inl a)) := by
      change vertexAngles (.inl ⟨d.1.shape,d.2.1.1⟩)
        (vertexIndexEquiv ⟨d.1.shape,d.2.1.1⟩ (vertexPartitionEquiv d.1.shape (.inl a))) ≠ none
      rw [actual_vertexAngles_cubic]
      exact Option.some_ne_none _
    exact (hB (hIndex.mp hA)).elim
  · rfl

def fullForestMarkedCode (d : FiniteForestSeed) : MarkedCode :=
  ⟨(fullForestTree d).1,(fullForestTree d).2,
    assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) d.2.1.2.1,
    Fin.cast (assembledForestIndex_degree d d.2.1.2.1).symm d.2.1.2.2.1,d.2.1.2.2.2⟩

theorem fullForestMarkedCode_vertex (d : FiniteForestSeed) :
    fullForestVertexEquiv d (finiteMarkedVertex (fullForestMarkedCode d)) = .inl d.2.1.2.1 :=
  assembledForestIndex_vertex d _

theorem fullForestMarkedCode_port (d : FiniteForestSeed) :
    finiteMarkedPort (fullForestMarkedCode d) = forestMarkedPort d := Fin.ext rfl

/-- With a physical red incoming leaf, assembly retains the original
address of each marked interior vertex exactly. -/
theorem fullForestMarkedCode_vertexAddress_of_red (d : FiniteForestSeed)
    (h : RootPortRed d.1) :
    (finiteMarkedVertex (fullForestMarkedCode d)).val =
      vertexAddress d.1.shape (interiorEmbedding d.1 d.2.1.2.1) := by
  let T := fullForestTree d
  let S := (forestUpTree d).1
  let A := (forestDownTree d).1
  let p := interiorEmbedding d.1 d.2.1.2.1
  let i := assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) d.2.1.2.1
  have hs : S = .nil := congrArg Sigma.fst (forestSlotTree_red d (.inl ()) h)
  have hRoot (s : Shape) (hs : s = .nil) (a : Shape) :
      vertexAddress (swingLeft s a) (swingNodeEquiv s a (.inl (nodeRootIndex s))) = none := by
    subst s
    rfl
  have hDown (s : Shape) (hs : s = .nil) (a : Shape) (v : NodeIndex a) :
      vertexAddress (swingLeft s a) (swingNodeEquiv s a (.inr v)) = some (nodeAddress a v) := by
    subst s
    rfl
  change (vertexIndexEquiv T (vertexPartitionEquiv T.1 i)).val = vertexAddress d.1.shape p
  rw [actual_vertexIndex_val]
  let z := forestSideIndex d.1 (fun j => (forestSlotTree d j).1) p
  have hI : vertexPartitionEquiv T.1 i = swingNodeEquiv S A z := by
    change (vertexPartitionEquiv (swingLeft S A))
      ((vertexPartitionEquiv (swingLeft S A)).symm (swingNodeEquiv S A z)) = _
    exact (vertexPartitionEquiv (swingLeft S A)).apply_symm_apply _
  rw [hI]
  change vertexAddress T.1 (swingNodeEquiv S A
    (forestSideIndex d.1 (fun j => (forestSlotTree d j).1) p)) = _
  cases hp : p with
  | inl u =>
    change vertexAddress (swingLeft S A) (swingNodeEquiv S A (.inl (nodeRootIndex S))) = none
    exact hRoot S hs A
  | inr v =>
    let b (j : LeafNodeIndex d.1.shape) := (forestDownTrees d j).1
    let w := (graftNodeIndexEquiv d.1.shape b).symm (graftSkeletonNode d.1.shape b v)
    change vertexAddress (swingLeft S A) (swingNodeEquiv S A (.inr w)) =
      some (nodeAddress d.1.shape v)
    rw [hDown S hs A]
    exact congrArg some (graftSkeletonNode_address d.1.shape b v)

/-- An original interior vertex with a downward address stays at
the corresponding actual vertex of the folded assembly. -/
theorem fullForestMarkedCode_vertexAddress_of_down (d : FiniteForestSeed) (D U : FiniteTree)
    (hD : forestDownTree d = D) (hU : forestUpTree d = U) (v : NodeIndex D.1)
    (hv : vertexAddress d.1.shape (interiorEmbedding d.1 d.2.1.2.1) = some (nodeAddress D.1 v)) :
    (finiteMarkedVertex (fullForestMarkedCode d)).val =
      vertexAddress (swingLeft U.1 D.1) (swingNodeEquiv U.1 D.1 (.inr v)) := by
  subst D
  subst U
  let T := fullForestTree d
  let S := (forestUpTree d).1
  let A := (forestDownTree d).1
  let p := interiorEmbedding d.1 d.2.1.2.1
  let i := assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) d.2.1.2.1
  let z := forestSideIndex d.1 (fun j => (forestSlotTree d j).1) p
  have hI : vertexPartitionEquiv T.1 i = swingNodeEquiv S A z := by
    change (vertexPartitionEquiv (swingLeft S A))
      ((vertexPartitionEquiv (swingLeft S A)).symm (swingNodeEquiv S A z)) = _
    exact (vertexPartitionEquiv (swingLeft S A)).apply_symm_apply _
  change (vertexIndexEquiv T (vertexPartitionEquiv T.1 i)).val = _
  rw [actual_vertexIndex_val,hI]
  change vertexAddress (swingLeft S A) (swingNodeEquiv S A z) = _
  change vertexAddress d.1.shape p = some (nodeAddress A v) at hv
  cases hp : p with
  | inl u =>
    rw [hp] at hv
    cases hv
  | inr j =>
    let b (k : LeafNodeIndex d.1.shape) := (forestDownTrees d k).1
    let w := (graftNodeIndexEquiv d.1.shape b).symm (graftSkeletonNode d.1.shape b j)
    have hw : nodeAddress A w = nodeAddress d.1.shape j := graftSkeletonNode_address d.1.shape b j
    have hJ : nodeAddress d.1.shape j = nodeAddress A v := by
      rw [hp] at hv
      exact Option.some.inj hv
    have hV : w = v := nodeAddress_injective A (hw.trans hJ)
    have hZ : z = .inr w := by
      dsimp only [z]
      rw [hp]
      rfl
    rw [hZ,hV]

private theorem fullForestRotation_patch_index (d : FiniteForestSeed) (i : InteriorIndex d.1) :
    fullForestRotation d
      (indexEquiv (fullForestTree d)
        (assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) i)) = 0 := by
  let T := fullForestTree d
  let v := indexEquiv T (assembledForestIndex d.1 (fun j => (forestSlotTree d j).1) i)
  have he : forestHalfVertexEquiv d (fullForestHalfIndex d v) = .inl i :=
    assembledForestIndex_vertex d i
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
      have hRed : d.1.redLeaf = some (.inl ()) :=
        (actualRedPiece_slot d.1 r).trans (congrArg some hl)
      have hB : forestUpTree d = finiteEmptyTree := forestSlotTree_red d (.inl ()) hRed
      change (if leftSpineNode (forestUpTree d).1 (nodeRootIndex (forestUpTree d).1)
        then 2 else 0) = _
      rw [hB]
      rfl
    | inr i => rfl

theorem fullForestMarkedCode_represents (d : FiniteForestSeed) (h : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    FiniteMarkedForestBaseRepresents (fullForestMarkedCode d) d := by
  let T := fullForestTree d
  let e := fullForestVertexEquiv d
  have hCount : forestLeafCount d = T.1.numLeaves + 1 := by
    let eLeaf := Equiv.subtypeEquiv e (fullForestLeaf d)
    rw [forestLeafCount_eq_card_actual, ← Nat.card_congr eLeaf,
      ← Nat.card_congr (actualLeafIndexEquiv T)]
    exact leafIndex_card T.1
  obtain ⟨a,ha,hGauge⟩ := fullForestCommonGauge d h hChild
  refine ⟨h,hCount,e,fullForestRotation d,a,ha,fullForestLeaf d,fullForestPairing d h,hGauge,
    fullForestMarkedCode_vertex d,?_⟩
  have hRot : fullForestRotation d (finiteMarkedVertex (fullForestMarkedCode d)) = 0 :=
    fullForestRotation_patch_index d d.2.1.2.1
  rw [hRot,fullForestMarkedCode_port]
  rfl

end WP.V5.Brownian.BC.FiniteForestCoding
