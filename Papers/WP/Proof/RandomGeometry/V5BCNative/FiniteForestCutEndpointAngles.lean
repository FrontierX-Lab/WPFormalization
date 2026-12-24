import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCutAtNode
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualParentTree.Parents
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.SideAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestNonrightAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalNonobtuse

/-! The incoming opposite angles of the two literal split halves are the
two original angles facing the actual selected seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ActualParentTree
open WP.V5.Brownian.BC.Geometry

def triangleOpposite (ab : ℝ × ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then Real.pi - ab.1 - ab.2 else if j = 1 then ab.1 else ab.2

def nodeOpposite : (s : Shape) → Coordinates s → NodeIndex s → Fin 3 → ℝ
  | .nil,_,_,_ => 0
  | .node () l r,x,.inl _,j => triangleOpposite (firstAngles l r x) j
  | .node () l r,x,.inr (.inl v),j => nodeOpposite l (leftCoordinates l r x) v j
  | .node () l r,x,.inr (.inr v),j => nodeOpposite r (rightCoordinates l r x) v j

private theorem turnBranch_rootOpposite_up (l r a : Shape) (x : Coordinates (.node () l r))
    (y : Coordinates a) :
    rootOpposite (.node () r a) (turnBranch l r a (x,y)).2 = (firstAngles l r x).1 := by
  rw [turnBranch_apply]
  change rootOpposite (.node () r a)
    ((WP.V5.BC.splitBranch r a).symm (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)) = _
  rw [rootOpposite_node,packed_first]
  simp only [rotateAngles]
  ring

private theorem turnBranchRight_rootOpposite_up (l r a : Shape) (x : Coordinates (.node () l r))
    (y : Coordinates a) :
    rootOpposite (.node () a l)
      (turnBranch r a l ((turnBranch l r a (x,y)).swap)).2 = (firstAngles l r x).2 := by
  change rootOpposite (.node () a l)
      (turnBranch r a l ((turnBranch l r a (x,y)).2,(turnBranch l r a (x,y)).1)).2 = _
  rw [turnBranch_rootOpposite_up,turnBranch_apply]
  change (firstAngles r a
    ((WP.V5.BC.splitBranch r a).symm (rotateAngles (firstAngles l r x),rightCoordinates l r x,y))).1 = _
  rw [packed_first]
  rfl

theorem nodeCut_rootOpposite_down (s a : Shape) (v : NodeIndex s)
    (x : Coordinates s) (y : Coordinates a) :
    rootOpposite (nodeCutShapes s a v).1 (nodeCutCoordinates s a v (x,y)).1 =
      nodeOpposite s x v 0 := by
  induction s generalizing a with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases v with _ | (v | v)
    · rfl
    · have h := hl (.node () r a) v (turnBranch l r a (x,y)).1 (turnBranch l r a (x,y)).2
      change rootOpposite (nodeCutShapes l (.node () r a) v).1
        (nodeCutCoordinates l (.node () r a) v (turnBranch l r a (x,y))).1 = _
      rw [h,turnBranch_apply]
      rfl
    · let z := turnBranch r a l ((turnBranch l r a (x,y)).swap)
      have h := hr (.node () a l) v z.1 z.2
      change rootOpposite (nodeCutShapes r (.node () a l) v).1
        (nodeCutCoordinates r (.node () a l) v z).1 = _
      rw [h]
      have hActive : z.1 = rightCoordinates l r x := by
        dsimp only [z]
        rw [turnBranch_apply]
        change (turnBranch r a l
          ((WP.V5.BC.splitBranch r a).symm
            (rotateAngles (firstAngles l r x),rightCoordinates l r x,y),leftCoordinates l r x)).1 = _
        rw [turnBranch_apply,packed_left]
      rw [hActive]
      rfl

private theorem parentIndex_leftNode (l r : Shape) (v : NodeIndex l) :
    parentIndex (.node () l r) (.inr (.inl v)) = liftLeftParent l r (parentIndex l v) := rfl

private theorem parentIndex_rightNode (l r : Shape) (v : NodeIndex r) :
    parentIndex (.node () l r) (.inr (.inr v)) = liftRightParent l r (parentIndex r v) := rfl

private theorem parentPort_leftNode (l r : Shape) (v : NodeIndex l) :
    parentPort (.node () l r) (.inr (.inl v)) =
      Sum.elim (fun _ => 1) (fun _ => parentPort l v) (parentIndex l v) := rfl

private theorem parentPort_rightNode (l r : Shape) (v : NodeIndex r) :
    parentPort (.node () l r) (.inr (.inr v)) =
      Sum.elim (fun _ => 2) (fun _ => parentPort r v) (parentIndex r v) := rfl

theorem nodeCut_rootOpposite_up (s a : Shape) (v : NodeIndex s)
    (x : Coordinates s) (y : Coordinates a) :
    rootOpposite (nodeCutShapes s a v).2 (nodeCutCoordinates s a v (x,y)).2 =
      match parentIndex s v with
      | .inl _ => rootOpposite a y
      | .inr i => nodeOpposite s x i (parentPort s v) := by
  induction s generalizing a with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases v with _ | (v | v)
    · rfl
    · let z := turnBranch l r a (x,y)
      have h := hl (.node () r a) v z.1 z.2
      rw [parentIndex_leftNode,parentPort_leftNode]
      change rootOpposite (nodeCutShapes l (.node () r a) v).2
        (nodeCutCoordinates l (.node () r a) v z).2 = _
      rw [h]
      cases hp : parentIndex l v with
      | inl e =>
        change rootOpposite (.node () r a) z.2 = (firstAngles l r x).1
        exact turnBranch_rootOpposite_up l r a x y
      | inr w =>
        have hActive : z.1 = leftCoordinates l r x := by
          dsimp only [z]
          rw [turnBranch_apply]
        change nodeOpposite l z.1 w (parentPort l v) =
          nodeOpposite l (leftCoordinates l r x) w (parentPort l v)
        rw [hActive]
    · let z := turnBranch r a l ((turnBranch l r a (x,y)).swap)
      have h := hr (.node () a l) v z.1 z.2
      rw [parentIndex_rightNode,parentPort_rightNode]
      change rootOpposite (nodeCutShapes r (.node () a l) v).2
        (nodeCutCoordinates r (.node () a l) v z).2 = _
      rw [h]
      cases hp : parentIndex r v with
      | inl e =>
        change rootOpposite (.node () a l) z.2 = (firstAngles l r x).2
        exact turnBranchRight_rootOpposite_up l r a x y
      | inr w =>
        have hActive : z.1 = rightCoordinates l r x := by
          dsimp only [z]
          rw [turnBranch_apply]
          change (turnBranch r a l
            ((WP.V5.BC.splitBranch r a).symm
              (rotateAngles (firstAngles l r x),rightCoordinates l r x,y),leftCoordinates l r x)).1 = _
          rw [turnBranch_apply,packed_left]
        change nodeOpposite r z.1 w (parentPort r v) =
          nodeOpposite r (rightCoordinates l r x) w (parentPort r v)
        rw [hActive]

private theorem nodeOpposite_cubic (s : Shape) (x : Coordinates s) (i : CubicIndex s)
    (j : Fin 3) : nodeOpposite s x (embedCubicNode s i) j =
      triangleOpposite (cubicAngles s x i) j := by
  induction s with
  | nil => exact Empty.elim i
  | node u l r hl hr =>
    cases u
    rcases i with _ | (i | i)
    · rfl
    · exact hl _ i
    · exact hr _ i

private theorem nodeOpposite_leaf (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (j : Fin 3) : nodeOpposite s x (embedLeafNode s i) j = 0 := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases i with i | i
    · exact hl _ i
    · exact hr _ i

/-- Opposite angles are indexed by the original ports, including the
zero-angle folded implicit leaf. -/
def vertexOpposite (s : Shape) (x : Coordinates s) (v : VertexIndex s) (j : Fin 3) : ℝ :=
  Sum.elim (fun _ => 0) (fun i => nodeOpposite s x i j) v

theorem actual_NonobtuseHalf_vertexOpposite (s : Shape) (x : Coordinates s) (θ : ℝ)
    (hx : StrictAdmissible θ s x) (v : VertexIndex s) (j : Fin 3) :
    NonobtuseHalf (.inl ⟨s, x⟩) (vertexIndexEquiv ⟨s, x⟩ v) j ↔
      vertexOpposite s x v j ≤ Real.pi / 2 := by
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv s).surjective v
  rcases i with i | (_ | i)
  · rw [actual_NonobtuseHalf_head _ _ _ (actual_vertexAngles_cubic ⟨s, x⟩ i) j]
    rw [vertexPartition_cubic]
    change headNonobtuse (cubicAngles s x i) j ↔
      nodeOpposite s x (embedCubicNode s i) j ≤ Real.pi / 2
    rw [nodeOpposite_cubic]
    let ab := cubicAngles s x i
    have h := strict_cubicAngles_positive s θ x hx i
    fin_cases j
    · change headNonobtuse ab 0 ↔ Real.pi - ab.1 - ab.2 ≤ Real.pi / 2
      rw [headNonobtuse_incoming_iff _ h]
      constructor <;> intro h' <;> linarith
    · exact headNonobtuse_left_iff _ h
    · exact headNonobtuse_right_iff _ h
  · rw [NonobtuseHalf,actual_vertexAngles_leaf]
    change True ↔ (0 : ℝ) ≤ Real.pi / 2
    exact ⟨fun _ => by positivity,fun _ => trivial⟩
  · rw [NonobtuseHalf,actual_vertexAngles_leaf,vertexPartition_leaf]
    change True ↔ nodeOpposite s x (embedLeafNode s i) j ≤ Real.pi / 2
    rw [nodeOpposite_leaf]
    exact ⟨fun _ => by positivity,fun _ => trivial⟩

theorem vertexOpposite_ne_half (s : Shape) (x : Coordinates s)
    (h : noRightCubicAngles ⟨s, x⟩) (v : VertexIndex s) (j : Fin 3) :
    vertexOpposite s x v j ≠ Real.pi / 2 := by
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv s).surjective v
  rcases i with i | (_ | i)
  · rw [vertexPartition_cubic]
    change nodeOpposite s x (embedCubicNode s i) j ≠ Real.pi / 2
    rw [nodeOpposite_cubic]
    obtain ⟨h₁,h₂,h₃⟩ := h i
    fin_cases j
    · change Real.pi - (cubicAngles s x i).1 - (cubicAngles s x i).2 ≠ Real.pi / 2
      exact fun hh => h₃ (by linarith)
    · exact h₁
    · exact h₂
  · change (0 : ℝ) ≠ Real.pi / 2
    exact ne_of_lt (by positivity)
  · rw [vertexPartition_leaf]
    change nodeOpposite s x (embedLeafNode s i) j ≠ Real.pi / 2
    rw [nodeOpposite_leaf]
    exact ne_of_lt (by positivity)

/-- Cutting a genuine sewn seam off the right-angle hyperplanes recovers
two strictly admissible half-type codes of the original finite tree. -/
theorem nodeCutCoordinates_strict_halfType (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (hn : noRightCubicAngles ⟨s, x⟩) (i : NodeIndex s)
    (hc : CutPair (.inl ⟨s, x⟩)
      (vertexIndexEquiv ⟨s, x⟩ (parentIndex s i)) (parentPort s i)
      (vertexIndexEquiv ⟨s, x⟩ (.inr i)) 0) :
    let z := nodeCutCoordinates s .nil i (x,WP.V5.BC.emptyCoordinates)
    StrictAdmissible (Real.pi / 2) (nodeCutShapes s .nil i).1 z.1 ∧
      StrictAdmissible (Real.pi / 2) (nodeCutShapes s .nil i).2 z.2 := by
  let y := WP.V5.BC.emptyCoordinates
  let z := nodeCutCoordinates s .nil i (x,y)
  have hJoined : joinedStrictAngles s .nil (x,y) := by
    refine ⟨hx,⟨le_rfl,Real.pi_pos⟩,?_⟩
    simpa only [rootOpposite_nil,add_zero] using free_rootOpposite_lt_pi s x hx
  have ⟨hDown,hUp,_⟩ := (nodeCutCoordinates_joinedStrictAngles s .nil i (x,y)).mpr hJoined
  have hDownAngle : rootOpposite (nodeCutShapes s .nil i).1 z.1 < Real.pi / 2 := by
    rw [nodeCut_rootOpposite_down]
    exact lt_of_le_of_ne ((actual_NonobtuseHalf_vertexOpposite s x 0 hx (.inr i) 0).mp hc.2.2)
      (vertexOpposite_ne_half s x hn (.inr i) 0)
  have hUpEq : rootOpposite (nodeCutShapes s .nil i).2 z.2 =
      vertexOpposite s x (parentIndex s i) (parentPort s i) := by
    rw [nodeCut_rootOpposite_up]
    cases parentIndex s i <;> rfl
  have hUpAngle : rootOpposite (nodeCutShapes s .nil i).2 z.2 < Real.pi / 2 := by
    rw [hUpEq]
    exact lt_of_le_of_ne
      ((actual_NonobtuseHalf_vertexOpposite s x 0 hx (parentIndex s i) (parentPort s i)).mp hc.2.1)
      (vertexOpposite_ne_half s x hn (parentIndex s i) (parentPort s i))
  have halfStrict (t : Shape) (u : Coordinates t) (hu : StrictAdmissible 0 t u)
      (ha : rootOpposite t u < Real.pi / 2) : StrictAdmissible (Real.pi / 2) t u :=
    (strict_root_iff t _ u).mpr ⟨by positivity,by linarith [Real.pi_pos],hu,by linarith⟩
  exact ⟨halfStrict _ _ hDown hDownAngle,halfStrict _ _ hUp hUpAngle⟩

private def noRightPair (ab : ℝ × ℝ) : Prop :=
  ab.1 ≠ Real.pi / 2 ∧ ab.2 ≠ Real.pi / 2 ∧ ab.1 + ab.2 ≠ Real.pi / 2

private theorem noRightPair_rotate (ab : ℝ × ℝ) (h : noRightPair ab) :
    noRightPair (rotateAngles ab) := by
  rcases h with ⟨h₁,h₂,h₃⟩
  refine ⟨h₂,fun h => h₃ ?_,fun h => h₁ ?_⟩ <;>
    dsimp [rotateAngles] at h <;> linarith

private theorem noRightCubicAngles_node_iff (l r : Shape) (x : Coordinates (.node () l r)) :
    noRightCubicAngles ⟨.node () l r,x⟩ ↔
      noRightPair (firstAngles l r x) ∧
        noRightCubicAngles ⟨l,leftCoordinates l r x⟩ ∧
        noRightCubicAngles ⟨r,rightCoordinates l r x⟩ := by
  constructor
  · intro h
    exact ⟨h (.inl ()),fun i => h (.inr (.inl i)),fun i => h (.inr (.inr i))⟩
  · rintro ⟨h₀,hL,hR⟩ (_ | (i | i))
    · exact h₀
    · exact hL i
    · exact hR i

private theorem turnBranch_noRight (l r a : Shape) (x : Coordinates (.node () l r))
    (y : Coordinates a) (hx : noRightCubicAngles ⟨.node () l r,x⟩)
    (hy : noRightCubicAngles ⟨a,y⟩) :
    noRightCubicAngles ⟨l,(turnBranch l r a (x,y)).1⟩ ∧
      noRightCubicAngles ⟨.node () r a,(turnBranch l r a (x,y)).2⟩ := by
  rw [turnBranch_apply]
  obtain ⟨h₀,hL,hR⟩ := (noRightCubicAngles_node_iff l r x).mp hx
  refine ⟨hL,(noRightCubicAngles_node_iff r a _).mpr ?_⟩
  rw [packed_first,packed_left,packed_right]
  exact ⟨noRightPair_rotate _ h₀,hR,hy⟩

/-- Both literal cut coordinates retain the full-measure nonright-angle
condition because their only changed cubic angles are cyclic rotations. -/
theorem nodeCutCoordinates_noRightCubicAngles (s a : Shape) (x : Coordinates s) (y : Coordinates a)
    (hx : noRightCubicAngles ⟨s, x⟩) (hy : noRightCubicAngles ⟨a,y⟩) (i : NodeIndex s) :
    let q := nodeCutCoordinates s a i (x,y)
    noRightCubicAngles ⟨(nodeCutShapes s a i).1,q.1⟩ ∧
      noRightCubicAngles ⟨(nodeCutShapes s a i).2,q.2⟩ := by
  induction s generalizing a with
  | nil => exact ⟨hx,hy⟩
  | node u l r hl hr =>
    cases u
    rcases i with _ | (i | i)
    · exact ⟨hx,hy⟩
    · obtain ⟨hL,hR⟩ := turnBranch_noRight l r a x y hx hy
      exact hl (.node () r a) _ _ hL hR i
    · obtain ⟨hL,hR⟩ := turnBranch_noRight l r a x y hx hy
      obtain ⟨hR',hL'⟩ := turnBranch_noRight r a l _ _ hR hL
      exact hr (.node () a l) _ _ hR' hL' i

/-- The opposite angles on the literal two halves, with the same port
order as their exact glued graph. -/
def gluedOpposite (s a : Shape) (z : Coordinates s × Coordinates a)
    (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3) : ℝ :=
  Sum.elim (fun i => nodeOpposite s z.1 i j) (fun i => nodeOpposite a z.2 i j) v

theorem triangleOpposite_rotate (ab : ℝ × ℝ) (j : Fin 3) :
    triangleOpposite (rotateAngles ab) ((finRotate 3).symm j) = triangleOpposite ab j := by
  fin_cases j
  · rfl
  · change Real.pi - ab.2 - (Real.pi - ab.1 - ab.2) = ab.1
    ring
  · rfl

private theorem turnNode_gluedOpposite (l r a : Shape)
    (x : Coordinates (.node () l r)) (y : Coordinates a)
    (v : NodeIndex (.node () l r) ⊕ NodeIndex a) (j : Fin 3) :
    gluedOpposite l (.node () r a) (turnBranch l r a (x,y))
        (turnNode l r a v) (turnNodePort l r a v j) =
      gluedOpposite (.node () l r) a (x,y) v j := by
  rw [turnBranch_apply]
  let ab := firstAngles l r x
  let z := (WP.V5.BC.splitBranch r a).symm (rotateAngles ab,rightCoordinates l r x,y)
  rcases v with (_ | (i | i)) | i
  · change triangleOpposite (firstAngles r a z) ((finRotate 3).symm j) = triangleOpposite ab j
    rw [packed_first,triangleOpposite_rotate]
  · rfl
  · change nodeOpposite r (leftCoordinates r a z) i j =
      nodeOpposite r (rightCoordinates l r x) i j
    rw [packed_left]
  · change nodeOpposite a (rightCoordinates r a z) i j = nodeOpposite a y i j
    rw [packed_right]

private theorem gluedOpposite_swap (s a : Shape) (z : Coordinates s × Coordinates a)
    (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3) :
    gluedOpposite a s z.swap ((Equiv.sumComm _ _) v) j = gluedOpposite s a z v j := by
  cases v <;> rfl

/-- The actual angle facing every original port survives the cut, with
the same vertex and port correspondences as its glued incidence graph. -/
theorem nodeCutVertexEquiv_gluedOpposite (s a : Shape) (i : NodeIndex s)
    (z : Coordinates s × Coordinates a) (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3) :
    gluedOpposite (nodeCutShapes s a i).1 (nodeCutShapes s a i).2
        (nodeCutCoordinates s a i z) (nodeCutVertexEquiv s a i v) (nodeCutPortEquiv s a i v j) =
      gluedOpposite s a z v j := by
  induction s generalizing a j with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases i with _ | (i | i)
    · rfl
    · exact (hl (.node () r a) i _ _ _).trans (turnNode_gluedOpposite l r a z.1 z.2 v j)
    · exact (hr (.node () a l) i _ _ _).trans
        ((turnNode_gluedOpposite r a l _ _ _ _).trans
          ((gluedOpposite_swap l (.node () r a) _ _ _).trans
            (turnNode_gluedOpposite l r a z.1 z.2 v j)))

/-- The selected original vertex keeps its incoming port and becomes the
actual top node of the downward half. -/
theorem nodeCutVertexEquiv_selected (s a : Shape) (i : NodeIndex s) :
    nodeCutVertexEquiv s a i (.inl i) = .inl (nodeRootIndex (nodeCutShapes s a i).1) ∧
      nodeCutPortEquiv s a i (.inl i) 0 = 0 := by
  induction s generalizing a with
  | nil => cases i; exact ⟨rfl,rfl⟩
  | node u l r hl hr =>
    cases u
    rcases i with u | (i | i)
    · cases u
      exact ⟨rfl,rfl⟩
    · exact hl (.node () r a) i
    · exact hr (.node () a l) i

/-- The coordinate assembly along the actual leftmost leaf preserves the
opposite angle at every physical port. -/
theorem swingNode_vertexOpposite (s a : Shape) (z : Coordinates s × Coordinates a)
    (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3) :
    vertexOpposite (swingLeft s a) (swingCoordinates s a z)
      (swingNodeEquiv s a v) (gluedSourcePort s a v j) = gluedOpposite s a z v j := by
  induction s generalizing a j with
  | nil => cases v <;> rfl
  | node u l r hl hr =>
    cases u
    have hP := congrArg (fun f : Equiv.Perm (Fin 3) => f j) (gluedSourcePort_turn l r a v)
    change vertexOpposite (swingLeft l (.node () r a))
      (swingCoordinates l (.node () r a) (turnBranch l r a z))
      (swingNodeEquiv l (.node () r a) (turnNode l r a v))
      (gluedSourcePort (.node () l r) a v j) = _
    rw [hP]
    exact (hl (.node () r a) _ _ _).trans (turnNode_gluedOpposite l r a z.1 z.2 v j)

theorem successorVertex_indexedOpposite (s : Shape) (x : Coordinates s)
    (v : VertexIndex s) (j : Fin 3) :
    vertexOpposite (successorShape s) (successorCoordinates s x)
      (successorVertexIndexEquiv s v) (successorPortEquiv s v j) = vertexOpposite s x v j := by
  rw [← recursiveVertex_eq_fixed,← recursivePort_eq_fixed]
  refine (swingNode_vertexOpposite s .nil (x,WP.V5.BC.emptyCoordinates)
    ((Equiv.sumComm Unit (NodeIndex s)) v) j).trans ?_
  cases v <;> rfl

/-- The coordinate-array readout agrees with the literal angle at the
corresponding original geometric vertex. -/
theorem vertexOpposite_actual (t : FiniteTree) (v : VertexIndex t.1) (j : Fin 3) :
    vertexOpposite t.1 t.2 v j =
      (vertexAngles (.inl t) (vertexIndexEquiv t v)).elim 0 (fun ab => triangleOpposite ab j) := by
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv t.1).surjective v
  cases i with
  | inl i =>
    rw [actual_vertexAngles_cubic,vertexPartition_cubic]
    exact nodeOpposite_cubic t.1 t.2 i j
  | inr i =>
    rw [actual_vertexAngles_leaf]
    cases i with
    | inl i => rfl
    | inr i =>
      rw [vertexPartition_leaf]
      exact nodeOpposite_leaf t.1 t.2 i j

end WP.V5.Brownian.BC.FiniteForestCoding
