import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestSewingInverse
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideCanonicalCover

/-! Every actual chart rooted at a specified physical leaf is a sewn
diagram of the two original finite forest halves. The original incoming
slot is detected by its genuine interval of physical leaf indices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ActualParentTree FiniteUniformRootMark FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry

def forestRerootTree (d : FiniteForestSeed) (k : ℕ) : FiniteTree :=
  let A := fullForestTree d
  ⟨afterLeafSuccessors A.1 k, afterLeafSuccessorsCoordinates A.1 k A.2⟩

/-- The exact finite folded angle diagram at the chosen physical leaf. -/
def forestRerootSewnDiagram (d : FiniteForestSeed) (k : ℕ) :
    SewnFiniteDiagram (forestDownTree d) (forestUpTree d) (forestRerootTree d k) := by
  let D := forestDownTree d
  let U := forestUpTree d
  let A := fullForestTree d
  let swap := Equiv.sumComm (NodeIndex D.1) (NodeIndex U.1)
  let V := swingNodeEquiv U.1 D.1
  let F := afterLeafSuccessorsVertices A.1 k
  let p := gluedSourcePort U.1 D.1
  let r := afterLeafSuccessorsPorts A.1 k
  refine ⟨swap.trans (V.trans F),fun v => (p (swap v)).trans (r (V (swap v))),?_,?_,?_⟩
  · intro v j
    dsimp only [Equiv.trans_apply,p,r]
    rw [gluedSourcePort_add_one,afterLeafSuccessorsPorts_add_one]
  · intro v w j l
    refine (afterLeafSuccessors_indexedPaired A.1 k _ _ _ _).trans
      ((swingNode_indexedPaired U.1 D.1 _ _ _ _).trans ?_)
    rcases v with v | v <;> rcases w with w | w <;> rfl
  · intro v j
    refine (afterLeafSuccessors_indexedOpposite A.1 A.2 k _ _).trans
      ((swingNode_vertexOpposite U.1 D.1 (U.2, D.2) _ _).trans ?_)
    cases v <;> rfl

/-- The original physical incoming leaf is in the upper sewn half at
precisely the original contiguous block of leaf indices. -/
theorem forestRerootSewnDiagram_root_incoming_iff (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) :
    (∃ a : NodeIndex (forestUpTree d).1,
      (forestRerootSewnDiagram d k.val).vertices (.inr a) = .inl ()) ↔
      k.val < (forestUpTree d).1.numLeaves := by
  let D := forestDownTree d
  let U := forestUpTree d
  let A := fullForestTree d
  let C := forestRerootSewnDiagram d k.val
  let l : LeafIndex A.1 := (leafOrder A.1).symm k
  have hl : leafOrder A.1 l = k := (leafOrder A.1).apply_symm_apply k
  obtain ⟨b,hb⟩ := (swingBoundaryEquiv U.1 D.1).surjective l
  have ha : afterLeafSuccessorsVertices A.1 k.val (vertexPartitionEquiv A.1 (.inr l)) =
      .inl () := (afterLeafSuccessorsVertices_at_incoming_iff A.1 k l).mpr hl
  have hV : swingNodeEquiv U.1 D.1
      (Sum.elim (fun a => .inl (embedLeafNode U.1 a)) (fun a => .inr (embedLeafNode D.1 a)) b) =
        vertexPartitionEquiv A.1 (.inr l) := by
    rw [← hb]
    exact swingNode_leaf U.1 D.1 b
  have hn : k.val = (leafOrder A.1 (swingBoundaryEquiv U.1 D.1 b)).val :=
    congrArg Fin.val (hl.symm.trans (congrArg (leafOrder A.1) hb.symm))
  cases b with
  | inl b =>
    have hK : k.val < U.1.numLeaves := by
      have hRank := swingBoundary_rank U.1 D.1 (.inl b)
      exact (hn.trans hRank).symm ▸ (leafNodeOrder U.1 b).isLt
    have hE : C.vertices (.inr (embedLeafNode U.1 b)) = .inl () := by
      change afterLeafSuccessorsVertices A.1 k.val
        (swingNodeEquiv U.1 D.1 (.inl (embedLeafNode U.1 b))) = _
      exact (congrArg (afterLeafSuccessorsVertices A.1 k.val) hV).trans ha
    exact iff_of_true ⟨_,hE⟩ hK
  | inr b =>
    have hK : ¬ k.val < U.1.numLeaves := by
      have hRank := swingBoundary_rank U.1 D.1 (.inr b)
      have hVal : k.val = U.1.numLeaves + (leafNodeOrder D.1 b).val := hn.trans hRank
      omega
    have hE : C.vertices (.inl (embedLeafNode D.1 b)) = .inl () := by
      change afterLeafSuccessorsVertices A.1 k.val
        (swingNodeEquiv U.1 D.1 (.inr (embedLeafNode D.1 b))) = _
      exact (congrArg (afterLeafSuccessorsVertices A.1 k.val) hV).trans ha
    exact iff_of_false (fun ⟨a,ha⟩ => by cases C.vertices.injective (ha.trans hE.symm)) hK

/-- Recover the original global root rank from the literal address
of the selected physical leaf in the upper angle tree. -/
theorem forestRerootSewnDiagram_rank_of_upperLeaf (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (a : LeafNodeIndex (forestUpTree d).1)
    (h : (forestRerootSewnDiagram d k.val).vertices
      (.inr (embedLeafNode (forestUpTree d).1 a)) = .inl ()) :
    k.val = (leafNodeOrder (forestUpTree d).1 a).val := by
  let U := forestUpTree d
  let D := forestDownTree d
  let A := fullForestTree d
  let e := swingNodeEquiv U.1 D.1
  let f := afterLeafSuccessorsVertices A.1 k.val
  let l := swingBoundaryEquiv U.1 D.1 (.inl a)
  have hSlot : e (.inl (embedLeafNode U.1 a)) = vertexPartitionEquiv A.1 (.inr l) :=
    swingNode_leaf U.1 D.1 (.inl a)
  have hRoot : f (vertexPartitionEquiv A.1 (.inr l)) = .inl () :=
    (congrArg f hSlot).symm.trans h
  have hK := (afterLeafSuccessorsVertices_at_incoming_iff A.1 k l).mp hRoot
  exact (congrArg Fin.val hK.symm).trans (swingBoundary_rank U.1 D.1 (.inl a))

/-- The exact original physical root in the incoming interval occurs at
an actual leaf node of the complete upper tree. -/
theorem forestRerootSewnDiagram_exists_upperLeaf (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1))
    (hK : k.val < (forestUpTree d).1.numLeaves) :
    ∃ a : LeafNodeIndex (forestUpTree d).1, (forestRerootSewnDiagram d k.val).vertices
      (.inr (embedLeafNode (forestUpTree d).1 a)) = .inl () := by
  let D := forestDownTree d
  let U := forestUpTree d
  let A := fullForestTree d
  let C := forestRerootSewnDiagram d k.val
  let l := (leafOrder A.1).symm k
  have hl : leafOrder A.1 l = k := (leafOrder A.1).apply_symm_apply k
  obtain ⟨b,hb⟩ := (swingBoundaryEquiv U.1 D.1).surjective l
  have hRoot := (afterLeafSuccessorsVertices_at_incoming_iff A.1 k l).mpr hl
  have hn : k.val = (leafOrder A.1 (swingBoundaryEquiv U.1 D.1 b)).val :=
    congrArg Fin.val (hl.symm.trans (congrArg (leafOrder A.1) hb.symm))
  cases b with
  | inl b =>
    refine ⟨b,?_⟩
    have hSlot : swingNodeEquiv U.1 D.1 (.inl (embedLeafNode U.1 b)) =
        vertexPartitionEquiv A.1 (.inr l) :=
      (swingNode_leaf U.1 D.1 (.inl b)).trans
        (congrArg (fun a => vertexPartitionEquiv A.1 (.inr a)) hb)
    exact (congrArg (afterLeafSuccessorsVertices A.1 k.val) hSlot).trans hRoot
  | inr b =>
    have hVal : k.val = U.1.numLeaves + (leafNodeOrder D.1 b).val :=
      hn.trans (swingBoundary_rank U.1 D.1 (.inr b))
    have hUpper : k.val < U.1.numLeaves := hK
    omega

private theorem upperLeaf_rank_of_mapped_node {U V : FiniteTree} (h : U = V)
    (a : LeafNodeIndex U.1) (b : LeafNodeIndex V.1)
    (hb : cast (congrArg (fun t : FiniteTree => NodeIndex t.1) h) (embedLeafNode U.1 a) =
      embedLeafNode V.1 b) : (leafNodeOrder U.1 a).val = (leafNodeOrder V.1 b).val := by
  cases h
  have hNodes : embedLeafNode U.1 a = embedLeafNode U.1 b := hb
  have hEq : a = b := by
    apply Sum.inr.inj
    apply (nodePartition U.1).symm.injective
    simpa only [nodePartition_leaf] using hNodes
  rw [hEq]

/-- The global root rank of an incoming chart is uniquely read from its
original positively oriented cut. -/
theorem forestRerootSewnDiagram_rank_of_cut (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (i : NodeIndex (forestRerootTree d k.val).1)
    (hD : (forestRerootSewnDiagram d k.val).vertices
      (.inl (nodeRootIndex (forestDownTree d).1)) = .inr i) :
    k.val = incomingCut_originalRootRank (forestRerootTree d k.val) i := by
  let T := forestRerootTree d k.val
  let C := forestRerootSewnDiagram d k.val
  obtain ⟨a,ha⟩ := forestRerootSewnDiagram_exists_upperLeaf d k hK
  obtain ⟨j,hj,hPort,_,_⟩ := C.incoming_seam_direction _ ha
  have hEq : j = i := Sum.inr.inj (hj.symm.trans hD)
  subst j
  obtain ⟨_,hU,_,hNodes⟩ := C.cutHalves_identification i hD hPort
  have hMap := hNodes (embedLeafNode (forestUpTree d).1 a)
  rw [ha] at hMap
  let b := (incomingCut_upperOriginalLeaf T i).choose
  have hB : incomingCutVertexEquiv T i (.inl ()) =
      .inr (embedLeafNode (incomingCutHalves T i).2.1 b) :=
    (incomingCut_upperOriginalLeaf T i).choose_spec
  have hE := Sum.inr.inj (hMap.symm.trans hB)
  exact (forestRerootSewnDiagram_rank_of_upperLeaf d k a ha).trans
    (upperLeaf_rank_of_mapped_node hU a b hE)

theorem forestRerootTree_underlying (d : FiniteForestSeed) (k : ℕ) :
    forgetMark ((cyclicMarkedCode^[k]) (fullForestMarkedCode d)) = forestRerootTree d k :=
  by
    let q := fullForestMarkedCode d
    change forgetMark ((cyclicMarkedCode^[k]) ⟨q.1,q.2.1,q.2.2⟩) = _
    rw [cyclicMarkedCode_iterate_angles_mark]
    rfl

private theorem vertexOpposite_at_root (A : FiniteTree) :
    vertexOpposite A.1 A.2 (.inr (nodeRootIndex A.1)) 0 = rootOpposite A.1 A.2 := by
  rcases A with ⟨s,x⟩
  cases s with
  | nil => rfl
  | node u l r => cases u; rfl

/-- For an incoming black slot, the original physical root selects an
actual original parent cut. Its two literal original halves are exactly
the two input chunks of this forest chart. -/
theorem forestReroot_incoming_black_cut_with_head (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1))
    (hK : k.val < (forestUpTree d).1.numLeaves) (hBlack : ¬ RootPortRed d.1)
    (h : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (hT : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2) :
    let T := forestRerootTree d k.val
    ∃ i : NodeIndex T.1,
      (forestRerootSewnDiagram d k.val).vertices (.inl (nodeRootIndex (forestDownTree d).1)) =
        .inr i ∧ parentCut T i ∧
      forestDownTree d = (incomingCutHalves T i).1 ∧
      forestUpTree d = (incomingCutHalves T i).2 := by
  let D := forestDownTree d
  let U := forestUpTree d
  let T := forestRerootTree d k.val
  let C := forestRerootSewnDiagram d k.val
  obtain ⟨a,ha⟩ := (forestRerootSewnDiagram_root_incoming_iff d k).mpr hK
  obtain ⟨i,hd,hpd,hu,hpu⟩ := C.incoming_seam_direction a ha
  have hSplit := C.eq_cutHalves i hd hpd
  refine ⟨i,hd,?_,hSplit.1,hSplit.2⟩
  have hD0 := C.opposite (.inl (nodeRootIndex D.1)) 0
  have hU0 := C.opposite (.inr (nodeRootIndex U.1)) 0
  rw [hd,hpd] at hD0
  rw [hu,hpu] at hU0
  change vertexOpposite T.1 T.2 (.inr i) 0 =
    vertexOpposite D.1 D.2 (.inr (nodeRootIndex D.1)) 0 at hD0
  change vertexOpposite T.1 T.2 (parentIndex T.1 i) (parentPort T.1 i) =
    vertexOpposite U.1 U.2 (.inr (nodeRootIndex U.1)) 0 at hU0
  rw [vertexOpposite_at_root] at hD0 hU0
  have hD := forestDownTree_strict d h hChild
  rw [patchIncomingType,ite_eq_right hBlack] at hD
  have hU : StrictAdmissible (Real.pi / 2) U.1 U.2 := by
    have hEq : U = d.2.2 ⟨.inl (),hBlack⟩ := forestSlotTree_black d (.inl ()) hBlack
    rw [hEq]
    exact hChild ⟨.inl (),hBlack⟩
  have hUpper := strict_root_sum U.1 _ U.2 hU
  have hLower := strict_root_sum D.1 _ D.2 hD
  have hPair := (actual_Paired_indexed T (parentIndex T.1 i) (parentPort T.1 i) (.inr i) 0).mpr
    (Or.inl (parent_indexedDirected T.1 i))
  refine ⟨hPair,(actual_NonobtuseHalf_vertexOpposite T.1 T.2 0 hT _ _).mpr ?_,
    (actual_NonobtuseHalf_vertexOpposite T.1 T.2 0 hT _ _).mpr ?_⟩
  · change vertexOpposite T.1 T.2 (parentIndex T.1 i) (parentPort T.1 i) ≤ Real.pi / 2
    rw [hU0]
    linarith
  · change vertexOpposite T.1 T.2 (.inr i) 0 ≤ Real.pi / 2
    rw [hD0]
    linarith

theorem forestReroot_incoming_black_cut (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1))
    (hK : k.val < (forestUpTree d).1.numLeaves) (hBlack : ¬ RootPortRed d.1)
    (h : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (hT : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2) :
    let T := forestRerootTree d k.val
    ∃ i : NodeIndex T.1, parentCut T i ∧
      forestDownTree d = (incomingCutHalves T i).1 ∧
      forestUpTree d = (incomingCutHalves T i).2 := by
  obtain ⟨i,_,hi,hD,hU⟩ := forestReroot_incoming_black_cut_with_head d k hK hBlack h hChild hT
  exact ⟨i,hi,hD,hU⟩

end WP.V5.Brownian.BC.FiniteForestCoding
