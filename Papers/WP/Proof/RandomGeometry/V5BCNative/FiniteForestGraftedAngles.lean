import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.GluedGraph
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalNonobtuse
import Papers.WP.Proof.RandomGeometry.V5BCNative.BoundaryPayload.FiniteTrace

/-! The unrotated graft and the outgoing root turn use the same exact
vertex angles as their original patch and child coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring CyclicReroot HeadBlob RootChildObservation ComponentPruning
open WP.V5.Brownian.BC.Geometry

def graftFiniteTree (s : Shape) (x : Coordinates s)
    (t : LeafNodeIndex s → Shape) (y : ∀ i, Coordinates (t i)) : FiniteTree :=
  ⟨graftLeafShapes s t, (splitGraftedLeaves s t).symm (x,y)⟩

private theorem observation_angles (c : Code) (p : List Bool) :
    ((trace c p).map (fun z => (nodeAngles c z.1,z.2))).bind Prod.fst =
      (trace c p).bind (fun z => nodeAngles c z.1) := by
  cases trace c p <;> rfl

theorem graftFiniteTree_retained_angles (s : Shape) (x : Coordinates s)
    (t : LeafNodeIndex s → Shape) (y : ∀ i, Coordinates (t i)) (z : CubicIndex s) :
    let A := graftFiniteTree s x t y
    vertexAngles (.inl A) (vertexIndexEquiv A (.inr ((graftNodeIndexEquiv s t).symm (.inl z)))) =
      vertexAngles (.inl ⟨s,x⟩) (vertexIndexEquiv ⟨s,x⟩ (.inr (embedCubicNode s z))) := by
  intro A
  have ha : nodeAddress A.1 ((graftNodeIndexEquiv s t).symm (.inl z)) =
      nodeAddress s (embedCubicNode s z) := by
    change nodeAddress (graftLeafShapes s t) _ = _
    rw [graftNodeIndexEquiv_address,(graftNodeIndexEquiv s t).apply_symm_apply]
  let p := nodeAddress s (embedCubicNode s z)
  have h := traceFrom_filledAngleTree_cubic (.inl A) s x (fun i => decode (t i) (y i)) z 0
  change observeFrom (.inl A) (.finite (filledAngleTree s x (fun i => decode (t i) (y i))),0) p =
    observeFrom (.inl A) (.finite (decode s x),0) p at h
  rw [observeFrom_finite (.inl A) (.inl ⟨s,x⟩) (decode s x) 0 p,
    ← decode_splitGraftedLeaves_symm] at h
  change ((trace (.inl A) p).map (fun q => (nodeAngles (.inl A) q.1,q.2))) =
    ((trace (.inl ⟨s,x⟩) p).map (fun q => (nodeAngles (.inl ⟨s,x⟩) q.1,q.2))) at h
  have he := congrArg (fun q : Option (Option (ℝ × ℝ) × ℝ) => q.bind Prod.fst) h
  change (trace (.inl A) (nodeAddress A.1 _)).bind (fun q => nodeAngles (.inl A) q.1) = _
  rw [ha]
  change (trace (.inl A) p).bind (fun q => nodeAngles (.inl A) q.1) =
    (trace (.inl ⟨s,x⟩) p).bind (fun q => nodeAngles (.inl ⟨s,x⟩) q.1)
  simpa only [observation_angles] using he

theorem graftFiniteTree_child_angles (s : Shape) (x : Coordinates s)
    (t : LeafNodeIndex s → Shape) (y : ∀ i, Coordinates (t i))
    (i : LeafNodeIndex s) (z : NodeIndex (t i)) :
    let A := graftFiniteTree s x t y
    let B : FiniteTree := ⟨t i,y i⟩
    vertexAngles (.inl A)
      (vertexIndexEquiv A (.inr ((graftNodeIndexEquiv s t).symm (.inr ⟨i,z⟩)))) =
      vertexAngles (.inl B) (vertexIndexEquiv B (.inr z)) := by
  intro A B
  let p := nodeAddress s (embedLeafNode s i)
  let q := nodeAddress (t i) z
  let C : Code := .inl ⟨s,x⟩
  have hp : ValidAddress C p := (vertexIndexEquiv ⟨s,x⟩ (.inr (embedLeafNode s i))).property
  have ha : nodeAddress A.1 ((graftNodeIndexEquiv s t).symm (.inr ⟨i,z⟩)) = p ++ q := by
    change nodeAddress (graftLeafShapes s t) _ = _
    rw [graftNodeIndexEquiv_address,(graftNodeIndexEquiv s t).apply_symm_apply]
  cases hz : trace C p with
  | none => simp [ValidAddress,hz] at hp
  | some old =>
    have h := traceFrom_filledAngleTree_leaf (.inl A) s x (fun i => decode (t i) (y i)) i 0
    change traceFrom (.inl A) (.finite (filledAngleTree s x (fun i => decode (t i) (y i))),0) p =
      (traceFrom (.inl A) (.finite (decode s x),0) p).map _ at h
    rw [BoundaryPayload.traceFrom_finite_sameCode (.inl A) C (decode s x) 0 p,
      ← decode_splitGraftedLeaves_symm] at h
    change trace (.inl A) p = (trace C p).map _ at h
    rw [hz] at h
    have hSub := actual_finite_subtree_observation (.inl A) p (decode B.1 B.2) old.2 h q
    rw [pack_decode] at hSub
    have he := congrArg (fun q : Option (Option (ℝ × ℝ) × ℝ) => q.bind Prod.fst) hSub
    change (trace (.inl A) (nodeAddress A.1 _)).bind (fun q => nodeAngles (.inl A) q.1) = _
    rw [ha]
    change (trace (.inl A) (p ++ q)).bind (fun z => nodeAngles (.inl A) z.1) =
      (trace (.inl B) q).bind (fun z => nodeAngles (.inl B) z.1)
    rw [observation_angles] at he
    cases hb : trace (.inl B) q <;> simpa only [hb,Option.map_none,Option.bind_none,
      Option.map_some,Option.bind_some] using he

/-- Splice two incoming sides in their original angular coordinates. -/
def swingFiniteTree (s a : FiniteTree) : FiniteTree :=
  ⟨swingLeft s.1 a.1, swingCoordinates s.1 a.1 (s.2,a.2)⟩

/-- The exact original rotation indicator at a genuine vertex of
either half. The second half retains its original sides. -/
def swingGraftRotation (s a : Shape) : NodeIndex s ⊕ NodeIndex a → Bool :=
  Sum.elim (leftSpineNode s) (fun _ => false)

theorem swingGraftRotation_port (s a : Shape) (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3) :
    gluedSourcePort s a v j = if swingGraftRotation s a v then (finRotate 3).symm j else j := by
  rcases v with i | i
  · unfold gluedSourcePort swingGraftRotation
    simp only [Sum.elim_inl]
    split <;> rfl
  · rfl

theorem swingFiniteTree_angles (s a : FiniteTree) (v : NodeIndex s.1 ⊕ NodeIndex a.1) :
    let A := swingFiniteTree s a
    vertexAngles (.inl A) (vertexIndexEquiv A (swingNodeEquiv s.1 a.1 v)) =
      (Sum.elim (fun z => vertexAngles (.inl s) (vertexIndexEquiv s (.inr z)))
        (fun z => vertexAngles (.inl a) (vertexIndexEquiv a (.inr z))) v).map
          (if swingGraftRotation s.1 a.1 v then rotateAngles else id) := by
  intro A
  rcases v with v | v
  · obtain ⟨z,rfl⟩ := (nodePartition s.1).symm.surjective v
    rcases z with c | i
    · rw [nodePartition_cubic]
      have hV := swingNode_cubic s.1 a.1 (.inl c)
      change swingNodeEquiv s.1 a.1 (.inl _) = _ at hV
      rw [hV]
      change vertexAngles (.inl A) (vertexIndexEquiv A (vertexPartitionEquiv A.1
        (.inl (swingCubicEquiv s.1 a.1 (.inl c))))) = _
      rw [actual_vertexAngles_cubic]
      have hOld := actual_vertexAngles_cubic s c
      rw [vertexPartition_cubic] at hOld
      change _ = (vertexAngles (.inl s) (vertexIndexEquiv s (.inr (embedCubicNode s.1 c)))).map
        (if leftSpineNode s.1 (embedCubicNode s.1 c) then rotateAngles else id)
      rw [hOld,leftSpineNode_cubic]
      have hC := swing_cubicAngles s.1 a.1 s.2 a.2 (.inl c)
      change cubicAngles A.1 A.2 _ = _ at hC
      rw [hC]
      unfold carriedCubicAngle
      simp only [Sum.elim_inl]
      split <;> rfl
    · rw [nodePartition_leaf]
      have hV := swingNode_leaf s.1 a.1 (.inl i)
      change swingNodeEquiv s.1 a.1 (.inl _) = _ at hV
      rw [hV]
      change vertexAngles (.inl A) (vertexIndexEquiv A (vertexPartitionEquiv A.1
        (.inr (swingBoundaryEquiv s.1 a.1 (.inl i))))) = _
      rw [actual_vertexAngles_leaf]
      have hOld := actual_vertexAngles_leaf s (.inr i)
      simp only [vertexPartition_leaf,embedLeaf,Sum.elim_inr] at hOld
      change none = (vertexAngles (.inl s) (vertexIndexEquiv s (.inr (embedLeafNode s.1 i)))).map _
      rw [hOld]
      rfl
  · obtain ⟨z,rfl⟩ := (nodePartition a.1).symm.surjective v
    rcases z with c | i
    · rw [nodePartition_cubic]
      have hV := swingNode_cubic s.1 a.1 (.inr c)
      change swingNodeEquiv s.1 a.1 (.inr _) = _ at hV
      rw [hV]
      change vertexAngles (.inl A) (vertexIndexEquiv A (vertexPartitionEquiv A.1
        (.inl (swingCubicEquiv s.1 a.1 (.inr c))))) = _
      rw [actual_vertexAngles_cubic]
      have hOld := actual_vertexAngles_cubic a c
      rw [vertexPartition_cubic] at hOld
      change _ = (vertexAngles (.inl a) (vertexIndexEquiv a (.inr (embedCubicNode a.1 c)))).map id
      rw [hOld]
      have hC := swing_cubicAngles s.1 a.1 s.2 a.2 (.inr c)
      change cubicAngles A.1 A.2 _ = _ at hC
      rw [hC]
      rfl
    · rw [nodePartition_leaf]
      have hV := swingNode_leaf s.1 a.1 (.inr i)
      change swingNodeEquiv s.1 a.1 (.inr _) = _ at hV
      rw [hV]
      change vertexAngles (.inl A) (vertexIndexEquiv A (vertexPartitionEquiv A.1
        (.inr (swingBoundaryEquiv s.1 a.1 (.inr i))))) = _
      rw [actual_vertexAngles_leaf]
      have hOld := actual_vertexAngles_leaf a (.inr i)
      simp only [vertexPartition_leaf,embedLeaf,Sum.elim_inr] at hOld
      change none = (vertexAngles (.inl a) (vertexIndexEquiv a (.inr (embedLeafNode a.1 i)))).map _
      rw [hOld]
      rfl

end WP.V5.Brownian.BC.FiniteForestCoding
