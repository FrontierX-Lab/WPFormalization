import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRedDataInverse
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRerootComponents

/-! The original marked component distinguishes the red incoming chart,
and the original root cut distinguishes its two actual red patch types. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteUniformRootMark ActualParentTree
open FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry

theorem forestIncomingRank_zero_of_red (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hr : RootPortRed d.1)
    (hK : k.val < (forestUpTree d).1.numLeaves) : k.val = 0 := by
  rw [forestUpTree_eq_empty_of_red d hr] at hK
  change k.val < 1 at hK
  omega

private theorem forestHalf_downHead_interior_of_nonNil (d : FiniteForestSeed)
    (hn : d.1.shape ≠ .nil) :
    ∃ i : InteriorIndex d.1,
      forestHalfVertexEquiv d (.inr (nodeRootIndex (forestDownTree d).1)) = .inl i := by
  have hIndex : forestPatchHalfIndex d (.inr (nodeRootIndex d.1.shape)) =
      .inr (nodeRootIndex (forestDownTree d).1) :=
    congrArg Sum.inr (graftSkeletonNode_root d.1.shape (fun j => (forestDownTrees d j).1))
  have hInterior : IsInterior d.1 (.inr (nodeRootIndex d.1.shape)) := by
    obtain ⟨⟨s,r⟩,⟨x,m⟩,c⟩ := d
    change s ≠ .nil at hn
    change IsInterior ⟨s,r⟩ (.inr (nodeRootIndex s))
    cases s with
    | nil => exact (hn rfl).elim
    | node u l r' => cases u; exact ⟨.inl (.inl ()),rfl⟩
  obtain ⟨i,hi⟩ := hInterior
  refine ⟨i,?_⟩
  rw [← hIndex,forestHalfVertexEquiv_patch,← hi]
  exact forestLiftPatchVertex_interior d i

/-- In the incoming red orientation the original root belongs to the
original marked component. Its original parent edge is cut exactly
when the marked patch is the red singleton. -/
theorem forestRedIncoming_original_component (d : FiniteForestSeed)
    (hr : RootPortRed d.1) (h : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    let A := fullForestTree d
    blobProjection (.inl A) (vertexIndexEquiv A (.inl ())) =
      blobProjection (.inl A) (finiteMarkedVertex (fullForestMarkedCode d)) ∧
    (parentCut A (nodeRootIndex A.1) ↔ d.1.shape = .nil) := by
  dsimp only
  let U := forestUpTree d
  let D := forestDownTree d
  let A := fullForestTree d
  let q := fullForestMarkedCode d
  let V := vertexIndexEquiv A
  let S := swingNodeEquiv U.1 D.1
  let E := fullForestVertexEquiv d
  let k : Fin (A.1.numLeaves + 1) := ⟨0,Nat.zero_lt_succ _⟩
  have hK : k.val < U.1.numLeaves := U.1.numLeaves_pos
  obtain ⟨a,ha⟩ := (forestRerootSewnDiagram_root_incoming_iff d k).mpr hK
  have hRoot : S (.inl a) = .inl () := ha
  have hHalf (v : ForestHalfIndex d) : E (V (S v)) = forestHalfVertexEquiv d v := by
    change forestHalfVertexEquiv d (S.symm (V.symm (V (S v)))) = _
    rw [V.symm_apply_apply,S.symm_apply_apply]
  obtain ⟨b,hb,hGauge⟩ := fullForestCommonGauge d h hChild
  have hComp := finiteForestBase_component_readout q d h hChild E (fullForestRotation d) b hb
    (fullForestLeaf d) (fullForestPairing d h) hGauge (fullForestMarkedCode_vertex d)
  have hRead : forestHalfVertexEquiv d (.inl a) = .inl (.inr (exactRedPiece d.1 (.inl ()) hr)) :=
    (forestHalfVertexEquiv_slot d (.inl ()) a).trans (forestGraftTagVertex_red d (.inl ()) hr a)
  have hRootRead : E (V (.inl ())) = .inl (.inr (exactRedPiece d.1 (.inl ()) hr)) :=
    (congrArg (fun u => E (V u)) hRoot).symm.trans ((hHalf (.inl a)).trans hRead)
  have hRootMarked := (hComp (V (.inl ()))).mp ⟨_,hRootRead⟩
  refine ⟨hRootMarked,?_⟩
  constructor
  · intro hCut
    by_contra hs
    obtain ⟨i,hi⟩ := forestHalf_downHead_interior_of_nonNil d hs
    let w := S (.inr (nodeRootIndex D.1))
    have hMarker := (hComp (V w)).mp ⟨i,(hHalf (.inr (nodeRootIndex D.1))).trans hi⟩
    have hEq := rootLeaf_component_singleton_of_cut A hCut (V w) (hMarker.trans hRootMarked.symm)
    have hBad := S.injective (((V.injective hEq)).trans hRoot.symm)
    have hc : Sum.inr (nodeRootIndex D.1) = Sum.inl a := hBad
    cases hc
  · intro hNil
    have hD : StrictAdmissible (Real.pi / 2) D.1 D.2 := by
      obtain ⟨⟨s,r⟩,⟨x,m⟩,kids⟩ := d
      change s = .nil at hNil
      change r = some (.inl ()) at hr
      subst s r
      exact hChild ⟨.inr (),by intro he; cases he⟩
    have hA : StrictAdmissible (Real.pi / 2) A.1 A.2 := by
      have hEq : A = D := fullForestTree_eq_down_of_red d hr
      rwa [hEq]
    have hA0 := fullForestTree_strict d h hChild
    by_contra hCut
    have hFalse := rootHeadIncomingRed_false_of_strictHalf A hA
    have hTrue := (rootHeadIncomingRed_iff_no_parentCut A hA0).mpr hCut
    rw [hFalse] at hTrue
    cases hTrue

end WP.V5.Brownian.BC.FiniteForestCoding
