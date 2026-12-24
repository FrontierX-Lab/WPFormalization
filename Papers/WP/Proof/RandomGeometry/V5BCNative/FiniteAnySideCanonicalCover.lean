import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideIncomingCutCover
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRootRedSeed

/-! Every original strict marked code away from the null angle boundaries
has its genuine incoming-slot forest chart, with the physical root in
that slot's actual subtree or at the retained red leaf. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common VertexRoot CyclicReroot ActualParentTree
open ComponentPruning ComponentPatch FiniteForestCoding FiniteUniformRootMark FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

private theorem incomingNonobtuse_iff_rootOpposite (t : FiniteTree) :
    incomingNonobtuse (decode t.1 t.2) ↔ rootOpposite t.1 t.2 ≤ Real.pi / 2 := by
  rcases t with ⟨s,x⟩
  cases s with
  | nil =>
    change True ↔ (0 : ℝ) ≤ Real.pi / 2
    exact ⟨fun _ => by positivity,fun _ => trivial⟩
  | node u l r =>
    cases u
    change Real.pi / 2 ≤ (firstAngles l r x).1 + (firstAngles l r x).2 ↔
      Real.pi - (firstAngles l r x).1 - (firstAngles l r x).2 ≤ Real.pi / 2
    constructor <;> intro h <;> linarith

theorem rootHeadIncomingRed_iff_no_parentCut (t : FiniteTree) (h : StrictAdmissible 0 t.1 t.2) :
    rootHeadIncomingRed (decode t.1 t.2) = true ↔ ¬parentCut t (nodeRootIndex t.1) := by
  classical
  let i := nodeRootIndex t.1
  have hp : Paired (.inl t) (vertexIndexEquiv t (.inl ())) 0 (vertexIndexEquiv t (.inr i)) 0 := by
    have hP := parent_indexedDirected t.1 i
    rw [parentIndex_root,parentPort_root] at hP
    exact (actual_Paired_indexed t _ _ _ _).mpr (Or.inl hP)
  have hr : NonobtuseHalf (.inl t) (vertexIndexEquiv t (.inl ())) 0 :=
    (actual_NonobtuseHalf_vertexOpposite t.1 t.2 0 h (.inl ()) 0).mpr (by positivity)
  have hO : vertexOpposite t.1 t.2 (.inr i) 0 = rootOpposite t.1 t.2 := by
    rcases t with ⟨s,x⟩
    cases s with
    | nil => rfl
    | node u l r => cases u; rfl
  have hCut : parentCut t i ↔ rootOpposite t.1 t.2 ≤ Real.pi / 2 := by
    unfold parentCut
    rw [parentIndex_root,parentPort_root]
    change (_ ∧ _ ∧ NonobtuseHalf (.inl t) (vertexIndexEquiv t (.inr i)) 0) ↔ _
    rw [actual_NonobtuseHalf_vertexOpposite t.1 t.2 0 h (.inr i) 0,hO,
      and_iff_right hr,and_iff_right hp]
  rw [rootHeadIncomingRed,decide_eq_true_eq,incomingNonobtuse_iff_rootOpposite,hCut]

/-- The single incoming-slot chart selected by the original physical root
already covers every original strict marked code on the nonright cells. -/
theorem exists_incomingChart_covering_marked_vertex (q : MarkedCode)
    (hx : StrictAdmissible 0 q.1 q.2.1) (hn : noRightCubicAngles (forgetMark q)) :
    ∃ (f : FiniteForestSeed) (k : Fin ((fullForestTree f).1.numLeaves + 1)),
      k.val < (forestUpTree f).1.numLeaves ∧
      forgetMark ((cyclicMarkedCode^[k.val]) (fullForestMarkedCode f)) = forgetMark q ∧
      (finiteMarkedVertex ((cyclicMarkedCode^[k.val]) (fullForestMarkedCode f))).val =
        (finiteMarkedVertex q).val ∧
      BlobPatchCell f.1 f.2.1.1 ∧
        ∀ j, StrictAdmissible (Real.pi / 2) (f.2.2 j).1 (f.2.2 j).2 := by
  let t := forgetMark q
  by_cases hRoot : blobProjection (.inl t) (vertexIndexEquiv t (.inl ())) =
      blobProjection (.inl t) (finiteMarkedVertex q)
  · by_cases hCut : parentCut t (nodeRootIndex t.1)
    · let f := rootLeafSeed t q.2.2.2.2
      have hR : fullForestMarkedCode f = q := rootLeafSeed_original_marked q hCut hRoot.symm
      refine ⟨f,⟨0,Nat.zero_lt_succ _⟩,(forestUpTree f).1.numLeaves_pos,?_,?_,
        rootLeafSeed_cells t _ hx hn hCut⟩
      · change forgetMark (fullForestMarkedCode f) = _
        rw [hR]
      · change (finiteMarkedVertex (fullForestMarkedCode f)).val = _
        rw [hR]
    · have hRed := (rootHeadIncomingRed_iff_no_parentCut t hx).mpr hCut
      obtain ⟨m,hTree,hMark,hCells⟩ := retainedRedSeed_covers_original_vertex q hx hn hRed hRoot.symm
      let f := retainedRedSeed t m
      exact ⟨f,⟨0,Nat.zero_lt_succ _⟩,(forestUpTree f).1.numLeaves_pos,hTree,hMark,hCells⟩
  · obtain ⟨i,⟨hi,hv⟩,_⟩ := cutComponent_incoming_unique t (finiteMarkedVertex q) hRoot
    obtain ⟨m,k,hBound,hTree,hMark,hCells⟩ := incomingCutSeed_covers_original_vertex q
      hx hn i hi hv.symm
    exact ⟨incomingCutSeed t i m,k,hBound,hTree,hMark,hCells⟩

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
