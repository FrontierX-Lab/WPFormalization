import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideVertexGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPatchRotationCells

/-! At the physical incoming slot, the literal original marked code
determines the angular chart, every complete child, and the root rank. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteUniformRootMark ActualParentTree
open FiniteAnySidePriorProposal RootPrefixGeometry
open FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry

private theorem forestReroot_markAddress (d : FiniteForestSeed) (k : ℕ) :
    (finiteMarkedVertex ((cyclicMarkedCode^[k]) (fullForestMarkedCode d))).val =
      (rerootGeometricVertex (fullForestTree d) k
        (finiteMarkedVertex (fullForestMarkedCode d))).val := by
  let T := fullForestTree d
  let q := fullForestMarkedCode d
  let v := (vertexIndexEquiv T).symm (finiteMarkedVertex q)
  have hV : (finiteMarkedVertex q).val = vertexAddress T.1 v := by
    rw [← actual_vertexIndex_val,Equiv.apply_symm_apply]
  have hRead : (rerootGeometricVertex T k (finiteMarkedVertex q)).val =
      vertexAddress (afterLeafSuccessors T.1 k) (afterLeafSuccessorsVertices T.1 k v) :=
    actual_vertexIndex_val (rerootAngleTree T k) (afterLeafSuccessorsVertices T.1 k v)
  exact (cyclicMarkedCode_iterate_original_address q T rfl v hV k).trans hRead.symm

private theorem forestIncomingBlack_readout (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (hBlack : ¬ RootPortRed d.1) (h : ForestCellSupport d)
    (T : FiniteTree) (hT : forestRerootTree d k.val = T) (hStrict : StrictAdmissible 0 T.1 T.2)
    (v : Vertex (.inl T)) (hv : v.val =
      (finiteMarkedVertex ((cyclicMarkedCode^[k.val]) (fullForestMarkedCode d))).val) :
    let P (i : NodeIndex T.1) := parentCut T i ∧
      blobProjection (.inl T) (vertexIndexEquiv T (.inr i)) = blobProjection (.inl T) v
    blobProjection (.inl T) (vertexIndexEquiv T (.inl ())) ≠ blobProjection (.inl T) v ∧
    ∃ i : NodeIndex T.1, P i ∧ (∀ j, P j → j = i) ∧
      forestDownTree d = (incomingCutHalves T i).1 ∧
      forestUpTree d = (incomingCutHalves T i).2 ∧
      k.val = incomingCut_originalRootRank T i := by
  subst T
  have hEq : v = rerootGeometricVertex (fullForestTree d) k.val
    (finiteMarkedVertex (fullForestMarkedCode d)) :=
      Subtype.ext (hv.trans (forestReroot_markAddress d _))
  subst v
  exact forestReroot_marked_black_cut_unique d k hK hBlack h.1 h.2 hStrict

private theorem forestIncomingRed_readout (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (hRed : RootPortRed d.1) (h : ForestCellSupport d)
    (T : FiniteTree) (hT : forestRerootTree d k.val = T)
    (v : Vertex (.inl T)) (hv : v.val =
      (finiteMarkedVertex ((cyclicMarkedCode^[k.val]) (fullForestMarkedCode d))).val) :
    blobProjection (.inl T) (vertexIndexEquiv T (.inl ())) = blobProjection (.inl T) v ∧
      (parentCut T (nodeRootIndex T.1) ↔ d.1.shape = .nil) ∧
      forestDownTree d = T ∧ k.val = 0 := by
  have hk := forestIncomingRank_zero_of_red d k hRed hK
  rw [hk] at hT
  change fullForestTree d = T at hT
  subst T
  have hRead := congrArg (fun j : ℕ =>
    (finiteMarkedVertex ((cyclicMarkedCode^[j]) (fullForestMarkedCode d))).val) hk
  have hv' : v = finiteMarkedVertex (fullForestMarkedCode d) := Subtype.ext (hv.trans hRead)
  subst v
  have hc := forestRedIncoming_original_component d hRed h.1 h.2
  exact ⟨hc.1,hc.2,(fullForestTree_eq_down_of_red d hRed).symm,hk⟩

private theorem forestVertexGeometry_eq_of_marked_readout (d e : FiniteForestSeed) (k : ℕ)
    (hUnmarked : forestUnmarkedGeometry d = forestUnmarkedGeometry e)
    (hMark : (finiteMarkedVertex ((cyclicMarkedCode^[k]) (fullForestMarkedCode d))).val =
        (finiteMarkedVertex ((cyclicMarkedCode^[k]) (fullForestMarkedCode e))).val) :
    forestVertexGeometry d = forestVertexGeometry e := by
  obtain ⟨p,⟨x,m⟩,kids⟩ := d
  obtain ⟨p',⟨x',m'⟩,kids'⟩ := e
  have hp : p = p' := congrArg Sigma.fst hUnmarked
  subst p'
  have hData : (x,kids) = (x',kids') := eq_of_heq (Sigma.mk.inj hUnmarked).2
  have hx : x = x' := congrArg Prod.fst hData
  have hk : kids = kids' := congrArg Prod.snd hData
  subst x' kids'
  let d : FiniteForestSeed := ⟨p,⟨x,m⟩,kids⟩
  let e : FiniteForestSeed := ⟨p,⟨x,m'⟩,kids⟩
  let T := fullForestTree d
  let i := (vertexIndexEquiv T).symm (finiteMarkedVertex (fullForestMarkedCode d))
  let j := (vertexIndexEquiv T).symm (finiteMarkedVertex (fullForestMarkedCode e))
  have hi : (finiteMarkedVertex (fullForestMarkedCode d)).val = vertexAddress T.1 i := by
    rw [← actual_vertexIndex_val,Equiv.apply_symm_apply]
  have hj : (finiteMarkedVertex (fullForestMarkedCode e)).val = vertexAddress T.1 j := by
    rw [← actual_vertexIndex_val,Equiv.apply_symm_apply]
  have hI := cyclicMarkedCode_iterate_original_address (fullForestMarkedCode d) T rfl i hi k
  have hJ := cyclicMarkedCode_iterate_original_address (fullForestMarkedCode e) T rfl j hj k
  have hEq := hI.symm.trans (hMark.trans hJ)
  have hVerts : i = j := by
    apply (afterLeafSuccessorsVertices T.1 k).injective
    apply (vertexIndexEquiv (rerootAngleTree T k)).injective
    apply Subtype.ext
    rw [actual_vertexIndex_val,actual_vertexIndex_val]
    exact hEq
  have hActual := congrArg (vertexIndexEquiv T) hVerts
  dsimp only [i,j] at hActual
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hActual
  let f := assembledForestIndex p (fun j => (forestSlotTree d j).1)
  have hIndex : f m.1 = f m'.1 := (indexEquiv T).injective hActual
  have hE := congrArg (fun i => fullForestVertexEquiv d (indexEquiv T i)) hIndex
  have hD := assembledForestIndex_vertex d m.1
  have hE' := assembledForestIndex_vertex d m'.1
  have hMark := Sum.inl.inj (hD.symm.trans (hE.trans hE'))
  exact congrArg (fun i : InteriorIndex p => (⟨p,⟨x,i⟩,kids⟩ : ForestVertexGeometry)) hMark

/-- With the actual physical root in the incoming slot, two genuine
charts covering the same original angular code and physical marked
vertex have literally identical chart data and original root rank. -/
theorem finiteForest_incomingChart_unique (d e : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1))
    (l : Fin ((fullForestTree e).1.numLeaves + 1))
    (hK : k.val < (forestUpTree d).1.numLeaves) (hL : l.val < (forestUpTree e).1.numLeaves)
    (hd : ForestCellSupport d) (he : ForestCellSupport e)
    (T : FiniteTree) (hStrict : StrictAdmissible 0 T.1 T.2) (v : Vertex (.inl T))
    (hTd : forestRerootTree d k.val = T) (hTe : forestRerootTree e l.val = T)
    (hMd : v.val = (finiteMarkedVertex ((cyclicMarkedCode^[k.val]) (fullForestMarkedCode d))).val)
    (hMe : v.val = (finiteMarkedVertex ((cyclicMarkedCode^[l.val]) (fullForestMarkedCode e))).val) :
    forestVertexGeometry d = forestVertexGeometry e ∧ k.val = l.val := by
  suffices h : forestUnmarkedGeometry d = forestUnmarkedGeometry e ∧ k.val = l.val by
    refine ⟨forestVertexGeometry_eq_of_marked_readout d e k.val h.1 ?_,h.2⟩
    rw [h.2] at hMd ⊢
    exact hMd.symm.trans hMe
  by_cases hRd : RootPortRed d.1 <;> by_cases hRe : RootPortRed e.1
  · obtain ⟨_,hDcut,hD,hrd⟩ := forestIncomingRed_readout d k hK hRd hd T hTd v hMd
    obtain ⟨_,hEcut,hE,hre⟩ := forestIncomingRed_readout e l hL hRe he T hTe v hMe
    refine ⟨?_,hrd.trans hre.symm⟩
    by_cases hCut : parentCut T (nodeRootIndex T.1)
    · exact forestUnmarkedGeometry_eq_of_red_singleton d e hRd hRe
        (hDcut.mp hCut) (hEcut.mp hCut) (hD.trans hE.symm)
    · exact forestUnmarkedGeometry_eq_of_red_head d e hRd hRe
        (fun h => hCut (hDcut.mpr h)) (fun h => hCut (hEcut.mpr h))
        hd.1 he.1 hd.2 he.2 (hD.trans hE.symm)
  · have hRed := forestIncomingRed_readout d k hK hRd hd T hTd v hMd
    have hBlack := forestIncomingBlack_readout e l hL hRe he T hTe hStrict v hMe
    exact (hBlack.1 hRed.1).elim
  · have hBlack := forestIncomingBlack_readout d k hK hRd hd T hTd hStrict v hMd
    have hRed := forestIncomingRed_readout e l hL hRe he T hTe v hMe
    exact (hBlack.1 hRed.1).elim
  · obtain ⟨_,i,_,hId,hDd,hUd,hkd⟩ := forestIncomingBlack_readout d k hK hRd hd T hTd hStrict v hMd
    obtain ⟨_,j,hJ,_,hDe,hUe,hke⟩ := forestIncomingBlack_readout e l hL hRe he T hTe hStrict v hMe
    have hij := hId j hJ
    subst j
    exact ⟨forestUnmarkedGeometry_eq_of_black_halves d e hRd hRe hd.1 he.1 hd.2 he.2
      (hDd.trans hDe.symm) (hUd.trans hUe.symm),hkd.trans hke.symm⟩

end WP.V5.Brownian.BC.FiniteForestCoding
