import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCutComponentReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRerootCoordinates

/-! Two genuine split halves recover the exact original rooted code by
swinging from the upper half and selecting the original leaf. The unique
root index lies in the measured contiguous upper-half boundary block. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

private theorem portTrans_add_one (a b : Equiv.Perm (Fin 3))
    (ha : ∀ j, a (j + 1) = a j + 1) (hb : ∀ j, b (j + 1) = b j + 1) (j : Fin 3) :
    (a.trans b) (j + 1) = (a.trans b) j + 1 := by
  simp only [Equiv.trans_apply,ha,hb]

private theorem turnNodePort_add_one (l r a : Shape)
    (v : NodeIndex (.node () l r) ⊕ NodeIndex a) (j : Fin 3) :
    turnNodePort l r a v (j + 1) = turnNodePort l r a v j + 1 := by
  rcases v with (_ | _) | _
  · change (finRotate 3).symm (j + 1) = (finRotate 3).symm j + 1
    fin_cases j <;> decide
  · rfl
  · rfl

theorem gluedSourcePort_add_one (s a : Shape)
    (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3) :
    gluedSourcePort s a v (j + 1) = gluedSourcePort s a v j + 1 := by
  rcases v with v | v
  · change (if leftSpineNode s v then (finRotate 3).symm else Equiv.refl _) (j + 1) =
      (if leftSpineNode s v then (finRotate 3).symm else Equiv.refl _) j + 1
    split_ifs
    · fin_cases j <;> decide
    · rfl
  · rfl

theorem nodeCutPortEquiv_add_one (s a : Shape) (i : NodeIndex s)
    (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3) :
    nodeCutPortEquiv s a i v (j + 1) = nodeCutPortEquiv s a i v j + 1 := by
  induction s generalizing a j with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases i with _ | (i | i)
    · rfl
    · exact portTrans_add_one _ _ (turnNodePort_add_one l r a v)
        (hl (.node () r a) i (turnNode l r a v)) j
    · exact portTrans_add_one _ _
        (portTrans_add_one _ _ (turnNodePort_add_one l r a v)
          (turnNodePort_add_one r a l ((Equiv.sumComm _ _) (turnNode l r a v))))
        (hr (.node () a l) i _) j

private theorem nodeCutVertexEquiv_old_leaf (s a : Shape) (i : NodeIndex s)
    (j : LeafNodeIndex a) : ∃ k : LeafNodeIndex (nodeCutShapes s a i).2,
    nodeCutVertexEquiv s a i (.inr (embedLeafNode a j)) =
      .inr (embedLeafNode (nodeCutShapes s a i).2 k) := by
  induction s generalizing a with
  | nil => exact ⟨j,rfl⟩
  | node u l r hl hr =>
    cases u
    rcases i with _ | (i | i)
    · exact ⟨j,rfl⟩
    · exact hl (.node () r a) i (.inr j)
    · exact hr (.node () a l) i (.inl j)

/-- The root of the original whole tree is a physical leaf of the
actual upper half produced by a cut at any covered node. -/
theorem incomingCut_upperOriginalLeaf (t : FiniteTree) (i : NodeIndex t.1) :
    let U := (incomingCutHalves t i).2
    ∃ a : LeafNodeIndex U.1, incomingCutVertexEquiv t i (.inl ()) =
      .inr (embedLeafNode U.1 a) :=
  nodeCutVertexEquiv_old_leaf t.1 .nil i ()

def incomingCut_originalRootRank (t : FiniteTree) (i : NodeIndex t.1) : ℕ :=
  (leafNodeOrder (incomingCutHalves t i).2.1 (incomingCut_upperOriginalLeaf t i).choose).val

def incomingCutAssembly (t : FiniteTree) (i : NodeIndex t.1) : FiniteTree :=
  let d := (incomingCutHalves t i).1
  let u := (incomingCutHalves t i).2
  ⟨swingLeft u.1 d.1,swingCoordinates u.1 d.1 (u.2,d.2)⟩

def incomingCutAssemblyVertices (t : FiniteTree) (i : NodeIndex t.1) :
    VertexIndex t.1 ≃ VertexIndex (incomingCutAssembly t i).1 :=
  let d := (incomingCutHalves t i).1
  let u := (incomingCutHalves t i).2
  (incomingCutVertexEquiv t i).trans ((Equiv.sumComm _ _).trans (swingNodeEquiv u.1 d.1))

def incomingCutAssemblyPorts (t : FiniteTree) (i : NodeIndex t.1)
    (v : VertexIndex t.1) : Equiv.Perm (Fin 3) :=
  let d := (incomingCutHalves t i).1
  let u := (incomingCutHalves t i).2
  (incomingCutPortEquiv t i v).trans
    (gluedSourcePort u.1 d.1 ((Equiv.sumComm _ _) (incomingCutVertexEquiv t i v)))

private theorem incomingCutAssemblyPorts_add_one (t : FiniteTree) (i : NodeIndex t.1)
    (v : VertexIndex t.1) (j : Fin 3) :
    incomingCutAssemblyPorts t i v (j + 1) = incomingCutAssemblyPorts t i v j + 1 :=
  portTrans_add_one _ _ (nodeCutPortEquiv_add_one t.1 .nil i _)
    (gluedSourcePort_add_one _ _ _) j

private theorem incomingCutAssembly_indexedPaired (t : FiniteTree) (i : NodeIndex t.1)
    (v w : VertexIndex t.1) (j k : Fin 3) :
    indexedPaired (incomingCutAssembly t i).1 (incomingCutAssemblyVertices t i v)
      (incomingCutAssemblyPorts t i v j) (incomingCutAssemblyVertices t i w)
      (incomingCutAssemblyPorts t i w k) ↔ indexedPaired t.1 v j w k := by
  let d := (incomingCutHalves t i).1
  let u := (incomingCutHalves t i).2
  have hSwap (a b : NodeIndex d.1 ⊕ NodeIndex u.1) (p q : Fin 3) :
      gluedPaired u.1 d.1 ((Equiv.sumComm _ _) a) p ((Equiv.sumComm _ _) b) q ↔
        gluedPaired d.1 u.1 a p b q := by
    rcases a with a | a <;> rcases b with b | b <;> rfl
  exact (swingNode_indexedPaired u.1 d.1 _ _ _ _).trans
    ((hSwap _ _ _ _).trans ((nodeCutVertexEquiv_gluedPaired t.1 .nil i _ _ j k).trans
      (initial_gluedPaired t.1 v j w k)))

private theorem incomingCutAssembly_indexedOpposite (t : FiniteTree) (i : NodeIndex t.1)
    (v : VertexIndex t.1) (j : Fin 3) :
    vertexOpposite (incomingCutAssembly t i).1 (incomingCutAssembly t i).2
      (incomingCutAssemblyVertices t i v) (incomingCutAssemblyPorts t i v j) =
        vertexOpposite t.1 t.2 v j := by
  let d := (incomingCutHalves t i).1
  let u := (incomingCutHalves t i).2
  have hSwap (a : NodeIndex d.1 ⊕ NodeIndex u.1) (p : Fin 3) :
      gluedOpposite u.1 d.1 (u.2,d.2) ((Equiv.sumComm _ _) a) p =
        gluedOpposite d.1 u.1 (d.2,u.2) a p := by
    cases a <;> rfl
  refine (swingNode_vertexOpposite u.1 d.1 (u.2,d.2) _ _).trans
    ((hSwap _ _).trans ((nodeCutVertexEquiv_gluedOpposite t.1 .nil i
      (t.2,WP.V5.BC.emptyCoordinates) _ j).trans ?_))
  cases v <;> rfl

/-- The upper-half chart followed by the unique original choice of
incoming leaf recovers the literal initial shape and every initial angle. -/
theorem incomingCutAssembly_original_root (t : FiniteTree) (i : NodeIndex t.1) :
    let A := incomingCutAssembly t i
    ∃! n : Fin (A.1.numLeaves + 1),
      afterLeafSuccessorsVertices A.1 n.val (incomingCutAssemblyVertices t i (.inl ())) = .inl () ∧
      n.val < (incomingCutHalves t i).2.1.numLeaves ∧
      (⟨afterLeafSuccessors A.1 n.val,afterLeafSuccessorsCoordinates A.1 n.val A.2⟩ : FiniteTree) = t := by
  let d := (incomingCutHalves t i).1
  let u := (incomingCutHalves t i).2
  let A := incomingCutAssembly t i
  obtain ⟨k,hK⟩ := nodeCutVertexEquiv_old_leaf t.1 .nil i ()
  let l := swingBoundaryEquiv u.1 d.1 (.inl k)
  let n := leafOrder A.1 l
  have hLeaf : incomingCutAssemblyVertices t i (.inl ()) = vertexPartitionEquiv A.1 (.inr l) := by
    have hE : incomingCutVertexEquiv t i (.inl ()) = .inr (embedLeafNode u.1 k) := hK
    change swingNodeEquiv u.1 d.1
      ((Equiv.sumComm _ _) (incomingCutVertexEquiv t i (.inl ()))) = _
    rw [hE]
    exact swingNode_leaf u.1 d.1 (.inl k)
  have hRoot : afterLeafSuccessorsVertices A.1 n.val
      (incomingCutAssemblyVertices t i (.inl ())) = .inl () := by
    rw [hLeaf]
    exact (afterLeafSuccessorsVertices_at_incoming_iff A.1 n l).mpr rfl
  have hRank : n.val = (leafNodeOrder u.1 k).val := swingBoundary_rank u.1 d.1 (.inl k)
  have hUpper : n.val < u.1.numLeaves := hRank ▸ (leafNodeOrder u.1 k).isLt
  let T : FiniteTree := ⟨afterLeafSuccessors A.1 n.val,afterLeafSuccessorsCoordinates A.1 n.val A.2⟩
  let E := (incomingCutAssemblyVertices t i).trans (afterLeafSuccessorsVertices A.1 n.val)
  let port (v : VertexIndex t.1) := (incomingCutAssemblyPorts t i v).trans
    (afterLeafSuccessorsPorts A.1 n.val (incomingCutAssemblyVertices t i v))
  have hRot (v : VertexIndex t.1) (j : Fin 3) : port v (j + 1) = port v j + 1 :=
    portTrans_add_one _ _ (incomingCutAssemblyPorts_add_one t i v)
      (afterLeafSuccessorsPorts_add_one A.1 n.val _) j
  have hPair (v w : VertexIndex t.1) (j k : Fin 3) (h : indexedPaired t.1 v j w k) :
      indexedPaired T.1 (E v) (port v j) (E w) (port w k) :=
    (afterLeafSuccessors_indexedPaired A.1 n.val _ _ _ _).mpr
      ((incomingCutAssembly_indexedPaired t i v w j k).mpr h)
  have hOpp (v : VertexIndex t.1) (j : Fin 3) :
      vertexOpposite T.1 T.2 (E v) (port v j) = vertexOpposite t.1 t.2 v j :=
    (afterLeafSuccessors_indexedOpposite A.1 A.2 n.val _ _).trans
      (incomingCutAssembly_indexedOpposite t i v j)
  refine ⟨n,⟨hRoot,hUpper,(finiteTree_eq_of_rooted_oriented_diagram t T E port hRoot
    hRot hPair hOpp).symm⟩,?_⟩
  rintro n' ⟨hRoot',_,_⟩
  rw [hLeaf] at hRoot'
  exact ((afterLeafSuccessorsVertices_at_incoming_iff A.1 n' l).mp hRoot').symm

/-- At the physical original root, the assembled cut chart recovers
all original vertex addresses, including the selected marked vertex. -/
theorem incomingCutAssembly_reroot_address (t : FiniteTree) (i : NodeIndex t.1)
    (k : ℕ)
    (hRoot : afterLeafSuccessorsVertices (incomingCutAssembly t i).1 k
        (incomingCutAssemblyVertices t i (.inl ())) = .inl ())
    (v : VertexIndex t.1) :
    vertexAddress (afterLeafSuccessors (incomingCutAssembly t i).1 k)
      (afterLeafSuccessorsVertices (incomingCutAssembly t i).1 k (incomingCutAssemblyVertices t i v)) =
        vertexAddress t.1 v := by
  let A := incomingCutAssembly t i
  let E := (incomingCutAssemblyVertices t i).trans (afterLeafSuccessorsVertices A.1 k)
  let port (v : VertexIndex t.1) := (incomingCutAssemblyPorts t i v).trans
    (afterLeafSuccessorsPorts A.1 k (incomingCutAssemblyVertices t i v))
  have hRot (v : VertexIndex t.1) (j : Fin 3) : port v (j + 1) = port v j + 1 :=
    portTrans_add_one _ _ (incomingCutAssemblyPorts_add_one t i v)
      (afterLeafSuccessorsPorts_add_one A.1 k _) j
  have hPair (v w : VertexIndex t.1) (j l : Fin 3) (h : indexedPaired t.1 v j w l) :
      indexedPaired (afterLeafSuccessors A.1 k) (E v) (port v j) (E w) (port w l) :=
    (afterLeafSuccessors_indexedPaired A.1 k _ _ _ _).mpr
      ((incomingCutAssembly_indexedPaired t i v w j l).mpr h)
  exact (rooted_oriented_diagram_address_port t.1 (afterLeafSuccessors A.1 k) E port
    hRoot hRot hPair v).1

end WP.V5.Brownian.BC.FiniteForestCoding
