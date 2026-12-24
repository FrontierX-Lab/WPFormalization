import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestIncomingDiagram
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestMarkedComponent

/-! The original cyclic leaf-root readout preserves the actual uncut
components. The physical head of a black incoming chart is its marked
component's original child endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ActualParentTree FiniteUniformRootMark FiniteAnySideBaseProposal
open FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

def rerootAngleTree (T : FiniteTree) (k : ℕ) : FiniteTree :=
  ⟨afterLeafSuccessors T.1 k, afterLeafSuccessorsCoordinates T.1 k T.2⟩

def rerootGeometricVertex (T : FiniteTree) (k : ℕ) :
    Vertex (.inl T) ≃ Vertex (.inl (rerootAngleTree T k)) :=
  ((vertexIndexEquiv T).symm.trans (afterLeafSuccessorsVertices T.1 k)).trans
    (vertexIndexEquiv (rerootAngleTree T k))

private theorem eqvGen_congr_equiv
    {α β : Type*} (R : α → α → Prop) (S : β → β → Prop) (e : α ≃ β)
    (h : ∀ x y, S (e x) (e y) ↔ R x y) (v w : α) :
    Relation.EqvGen S (e v) (e w) ↔ Relation.EqvGen R v w := by
  have transfer (a b : α) (p : Relation.EqvGen R a b) : Relation.EqvGen S (e a) (e b) := by
    induction p with
    | refl => exact .refl _
    | rel a b hp => exact .rel _ _ ((h a b).mpr hp)
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have untransfer (a b : β) (p : Relation.EqvGen S a b) :
      Relation.EqvGen R (e.symm a) (e.symm b) := by
    induction p with
    | refl => exact .refl _
    | rel a b hp =>
      apply Relation.EqvGen.rel
      apply (h (e.symm a) (e.symm b)).mp
      simpa only [Equiv.apply_symm_apply] using hp
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  refine ⟨fun p => ?_,transfer v w⟩
  simpa only [Equiv.symm_apply_apply] using untransfer _ _ p

/-- The original BC cut equivalence is invariant under the actual cyclic
rerooting at an arbitrary physical leaf. -/
theorem rerootGeometricVertex_blob_eq_iff (T : FiniteTree) (k : ℕ)
    (hT : StrictAdmissible 0 T.1 T.2)
    (hR : StrictAdmissible 0 (rerootAngleTree T k).1 (rerootAngleTree T k).2)
    (v w : Vertex (.inl T)) :
    blobProjection (.inl (rerootAngleTree T k)) (rerootGeometricVertex T k v) =
      blobProjection (.inl (rerootAngleTree T k)) (rerootGeometricVertex T k w) ↔
      blobProjection (.inl T) v = blobProjection (.inl T) w := by
  let S := rerootAngleTree T k
  let E := rerootGeometricVertex T k
  let F := afterLeafSuccessorsVertices T.1 k
  let port := afterLeafSuccessorsPorts T.1 k
  let old := vertexIndexEquiv T
  let new := vertexIndexEquiv S
  have hEq (a : VertexIndex T.1) : E (old a) = new (F a) := by
    change new (F (old.symm (old a))) = _
    rw [old.symm_apply_apply]
  have hp (a b : VertexIndex T.1) (j l : Fin 3) :
      Paired (.inl S) (new (F a)) (port a j) (new (F b)) (port b l) ↔
        Paired (.inl T) (old a) j (old b) l :=
    (actual_Paired_indexed S _ _ _ _).trans
      ((afterLeafSuccessors_indexedPaired T.1 k a b j l).trans
        (actual_Paired_indexed T _ _ _ _).symm)
  have hh (a : VertexIndex T.1) (j : Fin 3) :
      NonobtuseHalf (.inl S) (new (F a)) (port a j) ↔ NonobtuseHalf (.inl T) (old a) j := by
    have hOpp : vertexOpposite S.1 S.2 (F a) (port a j) =
        vertexOpposite T.1 T.2 a j := afterLeafSuccessors_indexedOpposite T.1 T.2 k a j
    rw [actual_NonobtuseHalf_vertexOpposite S.1 S.2 0 hR, hOpp,
      actual_NonobtuseHalf_vertexOpposite T.1 T.2 0 hT]
  have hNoncut (a b : Vertex (.inl T)) :
      NoncutNeighbours (.inl S) (E a) (E b) ↔ NoncutNeighbours (.inl T) a b := by
    obtain ⟨a,rfl⟩ := old.surjective a
    obtain ⟨b,rfl⟩ := old.surjective b
    rw [hEq,hEq]
    constructor
    · rintro ⟨j,l,hP,hCut⟩
      obtain ⟨j,rfl⟩ := (port a).surjective j
      obtain ⟨l,rfl⟩ := (port b).surjective l
      exact ⟨j,l,(hp a b j l).mp hP,
        fun ⟨ha,hb⟩ => hCut ⟨(hh a j).mpr ha,(hh b l).mpr hb⟩⟩
    · rintro ⟨j,l,hP,hCut⟩
      exact ⟨port a j,port b l,(hp a b j l).mpr hP,
        fun ⟨ha,hb⟩ => hCut ⟨(hh a j).mp ha,(hh b l).mp hb⟩⟩
  rw [blobProjection_eq_iff,blobProjection_eq_iff]
  exact eqvGen_congr_equiv _ _ E hNoncut v w

/-- The literal head of the down-side chart is physically a retained
patch vertex whenever the actual incoming slot is black. -/
theorem forestPatch_downHead_interior (d : FiniteForestSeed)
    (h : BlobPatchCell d.1 d.2.1.1) (hb : ¬ RootPortRed d.1) :
    ∃ i : InteriorIndex d.1,
      forestHalfVertexEquiv d (.inr (nodeRootIndex (forestDownTree d).1)) = .inl i := by
  have hIndex : forestPatchHalfIndex d (.inr (nodeRootIndex d.1.shape)) =
      .inr (nodeRootIndex (forestDownTree d).1) :=
    congrArg Sum.inr (graftSkeletonNode_root d.1.shape (fun j => (forestDownTrees d j).1))
  have hInterior : IsInterior d.1 (.inr (nodeRootIndex d.1.shape)) := by
    obtain ⟨⟨s,r⟩,⟨x,m⟩,c⟩ := d
    change BlobPatchCell ⟨s,r⟩ x at h
    change ¬ RootPortRed ⟨s,r⟩ at hb
    change IsInterior ⟨s,r⟩ (.inr (nodeRootIndex s))
    cases s with
    | nil =>
      cases r with
      | none =>
        have hNone := h.2.1
        simp [associatedCount_eq,redBit] at hNone
      | some j =>
        cases j with
        | inl j => cases j; exact (hb rfl).elim
        | inr j => cases j; exact ⟨.inr (),rfl⟩
    | node u l r' => cases u; exact ⟨.inl (.inl ()),rfl⟩
  obtain ⟨i,hi⟩ := hInterior
  refine ⟨i,?_⟩
  rw [← hIndex,forestHalfVertexEquiv_patch,← hi]
  exact forestLiftPatchVertex_interior d i

/-- The selected original uncut component of a chart with a black
incoming slot has its unique original cut at the chart's actual seam,
and both complete half trees are recovered there. -/
theorem forestReroot_marked_black_cut_unique (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1))
    (hK : k.val < (forestUpTree d).1.numLeaves) (hBlack : ¬ RootPortRed d.1)
    (h : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (hT : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2) :
    let A := fullForestTree d
    let T := forestRerootTree d k.val
    let mark := rerootGeometricVertex A k.val (finiteMarkedVertex (fullForestMarkedCode d))
    let P (i : NodeIndex T.1) := parentCut T i ∧
      blobProjection (.inl T) (vertexIndexEquiv T (.inr i)) = blobProjection (.inl T) mark
    blobProjection (.inl T) (vertexIndexEquiv T (.inl ())) ≠ blobProjection (.inl T) mark ∧
    ∃ i : NodeIndex T.1, P i ∧ (∀ j, P j → j = i) ∧
      forestDownTree d = (incomingCutHalves T i).1 ∧
      forestUpTree d = (incomingCutHalves T i).2 ∧
      k.val = incomingCut_originalRootRank T i := by
  let A := fullForestTree d
  let D := forestDownTree d
  let U := forestUpTree d
  let T := forestRerootTree d k.val
  let q0 := fullForestMarkedCode d
  let C := forestRerootSewnDiagram d k.val
  let R := rerootGeometricVertex A k.val
  let old := vertexIndexEquiv A
  let new := vertexIndexEquiv T
  let S := swingNodeEquiv U.1 D.1
  let E := fullForestVertexEquiv d
  let m := finiteMarkedVertex q0
  let c' : Code := .inl T
  have hA := fullForestTree_strict d h hChild
  obtain ⟨a,ha,hGauge⟩ := fullForestCommonGauge d h hChild
  have hComp := finiteForestBase_component_readout q0 d h hChild E (fullForestRotation d) a ha
    (fullForestLeaf d) (fullForestPairing d h) hGauge (fullForestMarkedCode_vertex d)
  have hHalf (v : ForestHalfIndex d) : E (old (S v)) = forestHalfVertexEquiv d v := by
    change forestHalfVertexEquiv d (S.symm (old.symm (old (S v)))) = _
    rw [old.symm_apply_apply,S.symm_apply_apply]
  have hReroot (v : ForestHalfIndex d) :
      R (old (S v)) = new (C.vertices ((Equiv.sumComm _ _) v)) := by
    let F := afterLeafSuccessorsVertices A.1 k.val
    have hC : C.vertices ((Equiv.sumComm _ _) v) = F (S v) := by
      cases v <;> rfl
    change new (F (old.symm (old (S v)))) = new (C.vertices ((Equiv.sumComm _ _) v))
    rw [old.symm_apply_apply]
    exact congrArg new hC.symm
  obtain ⟨r,hr⟩ := (forestRerootSewnDiagram_root_incoming_iff d k).mpr hK
  have hPhysicalRoot : R (old (S (.inl r))) = new (.inl ()) := by
    rw [hReroot]
    exact congrArg new hr
  have hOutside : blobProjection c' (new (.inl ())) ≠ blobProjection c' (R m) := by
    rw [← hPhysicalRoot]
    intro hQ
    have hOld := (rerootGeometricVertex_blob_eq_iff A k.val hA hT _ m).mp hQ
    obtain ⟨j,hj⟩ := (hComp (old (S (.inl r)))).mpr hOld
    have hj' := (hHalf (.inl r)).symm.trans hj
    have hSlot := (forestHalfVertexEquiv_slot d (.inl ()) r).trans
      (forestGraftTagVertex_black d (.inl ()) hBlack r)
    change forestHalfVertexEquiv d (.inl r) = _ at hSlot
    have hImpossible := hSlot.symm.trans hj'
    cases hImpossible
  obtain ⟨i,hi,hCut,hD,hU⟩ := forestReroot_incoming_black_cut_with_head d k hK hBlack h hChild hT
  have hHead : R (old (S (.inr (nodeRootIndex D.1)))) = new (.inr i) := by
    rw [hReroot]
    exact congrArg new hi
  have hIn : blobProjection c' (new (.inr i)) = blobProjection c' (R m) := by
    rw [← hHead]
    apply (rerootGeometricVertex_blob_eq_iff A k.val hA hT _ m).mpr
    apply (hComp (old (S (.inr (nodeRootIndex D.1))))).mp
    obtain ⟨l,hl⟩ := forestPatch_downHead_interior d h hBlack
    exact ⟨l,(hHalf (.inr (nodeRootIndex D.1))).trans hl⟩
  obtain ⟨j,hj,hUnique⟩ := cutComponent_incoming_unique T (R m) hOutside
  have hEq := hUnique i ⟨hCut,hIn⟩
  refine ⟨hOutside,i,⟨hCut,hIn⟩,fun b hb => (hUnique b hb).trans hEq.symm,hD,hU,?_⟩
  exact forestRerootSewnDiagram_rank_of_cut d k hK i hi

end WP.V5.Brownian.BC.FiniteForestCoding
