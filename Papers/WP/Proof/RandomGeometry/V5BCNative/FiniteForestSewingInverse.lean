import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestSplitRigidity
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestIncomingReassembly

/-! A recovered chart determines both entire angle trees on either
side of the literal selected seam of the original rooted tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ActualParentTree ComponentPorts
open WP.V5.Brownian.BC.Geometry

/-- An identification from two actual charts sewn at their incoming
ports to the original whole finite folded angle diagram. -/
structure SewnFiniteDiagram (D U T : FiniteTree) where
  vertices : NodeIndex D.1 ⊕ NodeIndex U.1 ≃ VertexIndex T.1
  ports : NodeIndex D.1 ⊕ NodeIndex U.1 → Equiv.Perm (Fin 3)
  portRotation : ∀ v j, ports v (j + 1) = ports v j + 1
  paired : ∀ v w j k, indexedPaired T.1 (vertices v) (ports v j) (vertices w) (ports w k) ↔
    gluedPaired D.1 U.1 v j w k
  opposite : ∀ v j, vertexOpposite T.1 T.2 (vertices v) (ports v j) =
    gluedOpposite D.1 U.1 (D.2, U.2) v j

private theorem no_node_pair_at_incoming (s : Shape) (w : NodeIndex s) (k : Fin 3) :
    ¬ nodePaired s (nodeRootIndex s) 0 w k := by
  intro h
  have hIn : indexedPaired s (.inl ()) 0 (.inr (nodeRootIndex s)) 0 :=
    (indexedPaired_incoming s () (nodeRootIndex s) 0 0).mpr ⟨rfl,rfl,rfl⟩
  have hV := indexedPaired_unique s (.inr (nodeRootIndex s)) (.inl ()) (.inr w) 0 0 k hIn.symm
    ((indexedPaired_nodes s (nodeRootIndex s) w 0 k).mpr h)
  cases hV.1

private theorem gluedPair_at_incoming (s a : Shape) (w : NodeIndex s ⊕ NodeIndex a) (k : Fin 3)
    (h : gluedPaired s a (.inl (nodeRootIndex s)) 0 w k) :
    w = .inr (nodeRootIndex a) ∧ k = 0 := by
  cases w with
  | inl w => exact (no_node_pair_at_incoming s w k h).elim
  | inr w => exact ⟨congrArg Sum.inr h.2.1,h.2.2.2⟩

private theorem indexedDirected_read_parent (s : Shape) (v w : VertexIndex s) (j k : Fin 3)
    (h : indexedDirected s v j w k) :
    ∃ i : NodeIndex s, w = .inr i ∧ k = 0 ∧ v = parentIndex s i ∧ j = parentPort s i := by
  cases w with
  | inl w =>
    cases w
    obtain ⟨_,_,hw,_⟩ := h
    cases hw
  | inr i =>
    have h0 := h.1
    subst k
    have hp := indexedPaired_unique s (.inr i) v (parentIndex s i) 0 j (parentPort s i)
      (Or.inr h) (Or.inr (parent_indexedDirected s i))
    exact ⟨i,rfl,rfl,hp.1,hp.2⟩

/-- If the original physical root belongs to the upper half, the sewn
end on the lower half is the original child, with its incoming port. -/
theorem SewnFiniteDiagram.incoming_seam_direction {D U T : FiniteTree}
    (C : SewnFiniteDiagram D U T) (a : NodeIndex U.1) (hRoot : C.vertices (.inr a) = .inl ()) :
    ∃ i : NodeIndex T.1, C.vertices (.inl (nodeRootIndex D.1)) = .inr i ∧
      C.ports (.inl (nodeRootIndex D.1)) 0 = 0 ∧
      C.vertices (.inr (nodeRootIndex U.1)) = parentIndex T.1 i ∧
      C.ports (.inr (nodeRootIndex U.1)) 0 = parentPort T.1 i := by
  let u : NodeIndex D.1 ⊕ NodeIndex U.1 := .inr (nodeRootIndex U.1)
  let d : NodeIndex D.1 ⊕ NodeIndex U.1 := .inl (nodeRootIndex D.1)
  have hPair := (C.paired u d 0 0).mpr ⟨rfl,rfl,rfl,rfl⟩
  rcases hPair with h | h
  · exact indexedDirected_read_parent T.1 _ _ _ _ h
  · obtain ⟨i,hi,_,hPar,_⟩ := indexedDirected_read_parent T.1 _ _ _ _ h
    let rel (v w : VertexIndex T.1) :=
      (∃ j k, indexedPaired T.1 v j w k) ∧
        v ≠ parentIndex T.1 i ∧ w ≠ parentIndex T.1 i
    have hAvoid (v : NodeIndex U.1) : C.vertices (.inr v) ≠ parentIndex T.1 i := by
      intro h
      have hBad : Sum.inr v = Sum.inl (nodeRootIndex D.1) :=
        C.vertices.injective (h.trans hPar.symm)
      cases hBad
    have hPath (a b : NodeIndex U.1)
        (h : Relation.EqvGen (fun v w => ∃ j k, nodePaired U.1 v j w k) a b) :
        Relation.EqvGen rel (C.vertices (.inr a)) (C.vertices (.inr b)) := by
      induction h with
      | refl => exact .refl _
      | rel a b h =>
        obtain ⟨j,k,h⟩ := h
        exact .rel _ _ ⟨⟨_,_,(C.paired (.inr a) (.inr b) j k).mpr h⟩,hAvoid a,hAvoid b⟩
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    have hBad := hPath a (nodeRootIndex U.1) (nodePaired_path U.1 a _)
    change Relation.EqvGen rel (C.vertices (.inr a)) (C.vertices u) at hBad
    rw [hRoot,hi] at hBad
    exact (no_root_path_avoiding_parent T.1 i hBad).elim

/-- Once the downward end of the actual sewn chart is read in the
original orientation, both complete half codes are determined. -/
theorem SewnFiniteDiagram.cutHalves_identification {D U T : FiniteTree} (C : SewnFiniteDiagram D U T)
    (i : NodeIndex T.1) (hi : C.vertices (.inl (nodeRootIndex D.1)) = .inr i)
    (hzero : C.ports (.inl (nodeRootIndex D.1)) 0 = 0) :
    let d := (incomingCutHalves T i).1
    let u := (incomingCutHalves T i).2
    ∃ (hD : D = d) (hU : U = u),
      (∀ v, incomingCutVertexEquiv T i (C.vertices (.inl v)) =
        .inl (cast (congrArg (fun t : FiniteTree => NodeIndex t.1) hD) v)) ∧
      (∀ v, incomingCutVertexEquiv T i (C.vertices (.inr v)) =
        .inr (cast (congrArg (fun t : FiniteTree => NodeIndex t.1) hU) v)) := by
  let d := (incomingCutHalves T i).1
  let u := (incomingCutHalves T i).2
  let E := C.vertices.trans (incomingCutVertexEquiv T i)
  let P v := (C.ports v).trans (incomingCutPortEquiv T i (C.vertices v))
  have hp (v w j k) : gluedPaired d.1 u.1 (E v) (P v j) (E w) (P w k) ↔
      gluedPaired D.1 U.1 v j w k :=
    (incomingCutVertexEquiv_paired T i (C.vertices v) (C.vertices w)
      (C.ports v j) (C.ports w k)).trans (C.paired v w j k)
  have hO (v j) : gluedOpposite d.1 u.1 (d.2, u.2) (E v) (P v j) =
      gluedOpposite D.1 U.1 (D.2, U.2) v j :=
    (incomingCutVertexEquiv_opposite T i (C.vertices v) (C.ports v j)).trans (C.opposite v j)
  have hD : E (.inl (nodeRootIndex D.1)) = .inl (nodeRootIndex d.1) := by
    change incomingCutVertexEquiv T i (C.vertices (.inl (nodeRootIndex D.1))) = _
    rw [hi]
    exact (nodeCutVertexEquiv_selected T.1 .nil i).1
  have hD0 : P (.inl (nodeRootIndex D.1)) 0 = 0 := by
    change incomingCutPortEquiv T i (C.vertices (.inl (nodeRootIndex D.1)))
      (C.ports (.inl (nodeRootIndex D.1)) 0) = 0
    rw [hi,hzero]
    exact (nodeCutVertexEquiv_selected T.1 .nil i).2
  have hSeam := (hp (.inl (nodeRootIndex D.1)) (.inr (nodeRootIndex U.1)) 0 0).mpr
    ⟨rfl,rfl,rfl,rfl⟩
  rw [hD,hD0] at hSeam
  obtain ⟨hU,hU0⟩ := gluedPair_at_incoming d.1 u.1 _ _ hSeam
  refine gluedHalves_identification_of_oriented_diagram D U d u E P hD hU hD0 hU0 ?_ hp hO
  intro v j
  change incomingCutPortEquiv T i (C.vertices v) (C.ports v (j + 1)) =
    incomingCutPortEquiv T i (C.vertices v) (C.ports v j) + 1
  rw [C.portRotation]
  exact nodeCutPortEquiv_add_one T.1 .nil i _ _

/-- Once the downward end of the actual sewn chart is read in the
original orientation, both complete half codes are determined. -/
theorem SewnFiniteDiagram.eq_cutHalves {D U T : FiniteTree} (C : SewnFiniteDiagram D U T)
    (i : NodeIndex T.1) (hi : C.vertices (.inl (nodeRootIndex D.1)) = .inr i)
    (hzero : C.ports (.inl (nodeRootIndex D.1)) 0 = 0) :
    D = (incomingCutHalves T i).1 ∧ U = (incomingCutHalves T i).2 := by
  obtain ⟨hD,hU,_,_⟩ := C.cutHalves_identification i hi hzero
  exact ⟨hD,hU⟩

end WP.V5.Brownian.BC.FiniteForestCoding
