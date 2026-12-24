import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestAnchorReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.OriginalRange

/-! The marked component stays on the downward side of its original
incoming cut. The trim at that side recovers its exact original interior
vertices from the actual component quotient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentOriginal
open WP.V5.Brownian.BC.Geometry

def incomingCutVertexEquiv (t : FiniteTree) (i : NodeIndex t.1) :
    VertexIndex t.1 ≃
      NodeIndex (incomingCutHalves t i).1.1 ⊕ NodeIndex (incomingCutHalves t i).2.1 :=
  (Equiv.sumComm Unit (NodeIndex t.1)).trans (nodeCutVertexEquiv t.1 .nil i)

def incomingCutPortEquiv (t : FiniteTree) (i : NodeIndex t.1) (v : VertexIndex t.1) :
    Equiv.Perm (Fin 3) :=
  nodeCutPortEquiv t.1 .nil i ((Equiv.sumComm Unit (NodeIndex t.1)) v)

theorem incomingCutVertexEquiv_paired (t : FiniteTree) (i : NodeIndex t.1)
    (v w : VertexIndex t.1) (j k : Fin 3) :
    gluedPaired (incomingCutHalves t i).1.1 (incomingCutHalves t i).2.1
      (incomingCutVertexEquiv t i v) (incomingCutPortEquiv t i v j)
      (incomingCutVertexEquiv t i w) (incomingCutPortEquiv t i w k) ↔
      indexedPaired t.1 v j w k :=
  (nodeCutVertexEquiv_gluedPaired t.1 .nil i _ _ j k).trans
    (initial_gluedPaired t.1 v j w k)

theorem incomingCutVertexEquiv_opposite (t : FiniteTree) (i : NodeIndex t.1)
    (v : VertexIndex t.1) (j : Fin 3) :
    gluedOpposite (incomingCutHalves t i).1.1 (incomingCutHalves t i).2.1
      ((incomingCutHalves t i).1.2,(incomingCutHalves t i).2.2)
      (incomingCutVertexEquiv t i v) (incomingCutPortEquiv t i v j) =
      vertexOpposite t.1 t.2 v j := by
  refine (nodeCutVertexEquiv_gluedOpposite t.1 .nil i (t.2,WP.V5.BC.emptyCoordinates)
    ((Equiv.sumComm Unit (NodeIndex t.1)) v) j).trans ?_
  cases v <;> rfl

private theorem rootOpposite_eq_nodeOpposite (s : Shape) (x : Coordinates s) :
    nodeOpposite s x (nodeRootIndex s) 0 = rootOpposite s x := by
  cases s with
  | nil => rfl
  | node u l r => cases u; rfl

theorem incomingCutComponent_stays_down (t : FiniteTree) (hx : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (i : NodeIndex t.1) (hi : parentCut t i)
    (v : Vertex (.inl t))
    (hv : blobProjection (.inl t) v = blobProjection (.inl t) (vertexIndexEquiv t (.inr i))) :
    let d := (incomingCutHalves t i).1
    ∃ j : NodeIndex d.1,
      incomingCutVertexEquiv t i ((vertexIndexEquiv t).symm v) = .inl j ∧
      blobProjection (.inl d) (vertexIndexEquiv d (.inr j)) =
        blobProjection (.inl d) (vertexIndexEquiv d (.inr (nodeRootIndex d.1))) := by
  let d := (incomingCutHalves t i).1
  let u := (incomingCutHalves t i).2
  let E := incomingCutVertexEquiv t i
  let port := incomingCutPortEquiv t i
  let old := vertexIndexEquiv t
  let down := vertexIndexEquiv d
  let head := blobProjection (.inl d) (down (.inr (nodeRootIndex d.1)))
  let P (v : Vertex (.inl t)) :=
    ∃ j : NodeIndex d.1, E (old.symm v) = .inl j ∧
      blobProjection (.inl d) (down (.inr j)) = head
  have ⟨hd,hu⟩ := nodeCutCoordinates_strict_halfType t.1 t.2 hx hn i hi
  have hPass (v w : Vertex (.inl t)) (hN : NoncutNeighbours (.inl t) v w) :
      P v → P w := by
    obtain ⟨a,rfl⟩ := old.surjective v
    obtain ⟨b,rfl⟩ := old.surjective w
    rintro ⟨j,hj,hHead⟩
    change E (old.symm (old a)) = .inl j at hj
    rw [old.symm_apply_apply] at hj
    obtain ⟨p,q,hPair,hNo⟩ := hN
    have hGlue := (incomingCutVertexEquiv_paired t i a b p q).mpr
      ((actual_Paired_indexed t a p b q).mp hPair)
    change gluedPaired d.1 u.1 (E a) (port a p) (E b) (port b q) at hGlue
    have hA := incomingCutVertexEquiv_opposite t i a p
    have hB := incomingCutVertexEquiv_opposite t i b q
    change gluedOpposite d.1 u.1 (d.2,u.2) (E a) (port a p) = _ at hA
    change gluedOpposite d.1 u.1 (d.2,u.2) (E b) (port b q) = _ at hB
    rw [hj] at hGlue hA
    cases hb : E b with
    | inl k =>
      rw [hb] at hGlue hB
      have hDownPair : Paired (.inl d) (down (.inr j)) (port a p)
          (down (.inr k)) (port b q) :=
        (actual_Paired_indexed d _ _ _ _).mpr ((indexedPaired_nodes d.1 _ _ _ _).mpr hGlue)
      have hDownNoncut : NoncutNeighbours (.inl d) (down (.inr j)) (down (.inr k)) := by
        refine ⟨port a p,port b q,hDownPair,?_⟩
        rintro ⟨hu,hv⟩
        apply hNo
        have ha' := (actual_NonobtuseHalf_vertexOpposite d.1 d.2 _ hd _ _).mp hu
        have hb' := (actual_NonobtuseHalf_vertexOpposite d.1 d.2 _ hd _ _).mp hv
        refine ⟨(actual_NonobtuseHalf_vertexOpposite t.1 t.2 0 hx a p).mpr ?_,
          (actual_NonobtuseHalf_vertexOpposite t.1 t.2 0 hx b q).mpr ?_⟩
        · rwa [← hA]
        · rwa [← hB]
      refine ⟨k,?_,?_⟩
      · exact (congrArg E (old.symm_apply_apply b)).trans hb
      · exact ((blobProjection_eq_iff _ _ _).mpr
          (Relation.EqvGen.rel _ _ hDownNoncut)).symm.trans hHead
    | inr k =>
      rw [hb] at hGlue hB
      obtain ⟨hjRoot,hkRoot,hp,hq⟩ := hGlue
      have hDownL := strict_root_sum d.1 _ d.2 hd
      have hUpL := strict_root_sum u.1 _ u.2 hu
      have ha' : vertexOpposite t.1 t.2 a p ≤ Real.pi / 2 := by
        rw [← hA,hjRoot,hp]
        change nodeOpposite d.1 d.2 (nodeRootIndex d.1) 0 ≤ Real.pi / 2
        rw [rootOpposite_eq_nodeOpposite]
        linarith
      have hb' : vertexOpposite t.1 t.2 b q ≤ Real.pi / 2 := by
        rw [← hB,hkRoot,hq]
        change nodeOpposite u.1 u.2 (nodeRootIndex u.1) 0 ≤ Real.pi / 2
        rw [rootOpposite_eq_nodeOpposite]
        linarith
      exact (hNo ⟨(actual_NonobtuseHalf_vertexOpposite t.1 t.2 0 hx a p).mpr ha',
        (actual_NonobtuseHalf_vertexOpposite t.1 t.2 0 hx b q).mpr hb'⟩).elim
  have hInvariant (v w : Vertex (.inl t))
      (h : Relation.EqvGen (NoncutNeighbours (.inl t)) v w) : P v ↔ P w := by
    induction h with
    | refl => rfl
    | rel v w h =>
      refine ⟨hPass v w h,hPass w v ?_⟩
      exact ⟨h.choose_spec.choose,h.choose,h.choose_spec.choose_spec.1.symm,
        fun hh => h.choose_spec.choose_spec.2 ⟨hh.2,hh.1⟩⟩
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  apply (hInvariant v _ ((blobProjection_eq_iff _ _ _).mp hv)).mpr
  refine ⟨nodeRootIndex d.1,?_,rfl⟩
  change E (old.symm (old (.inr i))) = _
  rw [old.symm_apply_apply]
  exact (nodeCutVertexEquiv_selected t.1 .nil i).1

end WP.V5.Brownian.BC.FiniteForestCoding
