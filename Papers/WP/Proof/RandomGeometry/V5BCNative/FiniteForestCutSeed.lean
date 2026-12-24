import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestIncomingReassembly
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedRoot

/-! The patch and complete black descendants read at an original incoming
cut are fed back through the same forest assembly used by the frozen law.
This reconstructs the exact original angular code when rerooted at its
original physical leaf. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry

def incomingCutPatch (t : FiniteTree) (i : NodeIndex t.1) : PatchShape :=
  let d := (incomingCutHalves t i).1
  candidatePatch (crop (decode d.1 d.2)) false

def incomingCutSeed (t : FiniteTree) (i : NodeIndex t.1)
    (m : PatchRootMark (incomingCutPatch t i)) : FiniteForestSeed :=
  let d := (incomingCutHalves t i).1
  let u := (incomingCutHalves t i).2
  let a := decode d.1 d.2
  ⟨incomingCutPatch t i,⟨candidateAngles (crop a) false,m⟩,croppedPatchChildren a u false⟩

theorem incomingCutSeed_cells (t : FiniteTree) (hx : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (i : NodeIndex t.1) (hi : parentCut t i)
    (m : PatchRootMark (incomingCutPatch t i)) :
    let f := incomingCutSeed t i m
    BlobPatchCell f.1 f.2.1.1 ∧
      ∀ j, StrictAdmissible (Real.pi / 2) (f.2.2 j).1 (f.2.2 j).2 := by
  have h := incomingCutHalves_patch t hx hn i hi
  exact ⟨h.1,h.2.1⟩

private theorem finiteTree_eq_empty_of_nil (t : FiniteTree) (h : t.1 = .nil) :
    t = finiteEmptyTree := by
  rcases t with ⟨s,x⟩
  change s = .nil at h
  subst s
  exact congrArg (fun y : Coordinates .nil => (⟨.nil,y⟩ : FiniteTree)) (Subsingleton.elim _ _)

theorem incomingCutSeed_forestUpTree (t : FiniteTree) (i : NodeIndex t.1)
    (m : PatchRootMark (incomingCutPatch t i)) :
    forestUpTree (incomingCutSeed t i m) = (incomingCutHalves t i).2 := by
  let f := incomingCutSeed t i m
  have hRoot : ¬RootPortRed f.1 := by
    change ¬RootPortRed (incomingCutPatch t i)
    rw [incomingCutPatch,ComponentAdmissible.candidate_RootPortRed]
    decide
  exact forestSlotTree_black f (.inl ()) hRoot

theorem incomingCutSeed_forestDownTree (t : FiniteTree) (hx : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (i : NodeIndex t.1) (hi : parentCut t i)
    (m : PatchRootMark (incomingCutPatch t i)) :
    forestDownTree (incomingCutSeed t i m) = (incomingCutHalves t i).1 := by
  let f := incomingCutSeed t i m
  let d := (incomingCutHalves t i).1
  let a := decode d.1 d.2
  let c := crop a
  have hLeaf (j : LeafNodeIndex f.1.shape) : forestDownTrees f j = croppedLeafCell c j := by
    by_cases h : f.1.redLeaf = some (.inr j)
    · have h' : firstRed c = some j := by
        change (firstRed c).map Sum.inr = some (.inr j) at h
        cases hRed : firstRed c with
        | none => simp [hRed] at h
        | some k =>
          have hk : some (.inr k : LeafIndex f.1.shape) = some (.inr j) := by
            simpa only [hRed,Option.map_some] using h
          exact congrArg some (Sum.inr.inj (Option.some.inj hk))
      exact (forestSlotTree_red f (.inr j) h).trans
        (finiteTree_eq_empty_of_nil _ (croppedLeafCell_red_shape c j h')).symm
    · exact forestSlotTree_black f (.inr j) h
  have hL : forestDownTrees f = fun j => croppedLeafCell c j := funext hLeaf
  change graftFiniteTree f.1.shape f.2.1.1 (fun j => (forestDownTrees f j).1)
    (fun j => (forestDownTrees f j).2) = d
  rw [hL]
  exact (incomingCutHalves_patch t hx hn i hi).2.2.symm

/-- In this actual incoming-cut chart, rerooting the reconstructed genuine
forest at the old leaf recovers the original finite angular code. -/
theorem incomingCutSeed_original_root (t : FiniteTree) (hx : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (i : NodeIndex t.1) (hi : parentCut t i)
    (m : PatchRootMark (incomingCutPatch t i)) :
    let f := incomingCutSeed t i m
    let A := fullForestTree f
    ∃ n : Fin (A.1.numLeaves + 1), n.val < (forestUpTree f).1.numLeaves ∧
      (⟨afterLeafSuccessors A.1 n.val,afterLeafSuccessorsCoordinates A.1 n.val A.2⟩ : FiniteTree) = t := by
  let f := incomingCutSeed t i m
  have hU := incomingCutSeed_forestUpTree t i m
  have hD := incomingCutSeed_forestDownTree t hx hn i hi m
  have hA : fullForestTree f = incomingCutAssembly t i := by
    change swingFiniteTree (forestUpTree f) (forestDownTree f) = _
    rw [hU,hD]
    rfl
  change ∃ n : Fin ((fullForestTree f).1.numLeaves + 1), _ ∧ _
  rw [hA,hU]
  obtain ⟨n,⟨_,hN,hEq⟩,_⟩ := incomingCutAssembly_original_root t i
  exact ⟨n,hN,hEq⟩

end WP.V5.Brownian.BC.FiniteForestCoding
