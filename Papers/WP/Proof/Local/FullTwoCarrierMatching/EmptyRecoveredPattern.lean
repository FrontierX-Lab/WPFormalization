import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyReading

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)(M:EmptyMatching D c d p hEmpty)
local notation "L"=>emptyPhysicalFirst D c d p hEmpty M
local notation "Q"=>emptyPhysicalSecond D c d p hEmpty M
local notation "A"=>contractedCut D c d hcd
local notation "z"=>contractedRoot D c d hcd
local notation "J"=>combinedLab D c d hcd L Q
include M

/-- Every original edge of a complete empty-branch matching is retained
as an auxiliary self edge, including the case of two root vertices. -/
theorem emptyMatching_all_auxiliary (q:Fin r×Fin 2):(A).edgeVertex q=z:=
  (contractVertex_eq_root_iff D c d hcd (D.edgeVertex q)).mpr
    (emptyMatching_all_roots D c d p hEmpty M _)

/-- Reading the physical labels of ANY complete matching recovers exactly
its stored full pattern, including its empty exterior partition. -/
theorem emptyMatching_recovers_pattern:
    completeJointPattern D c d hcd L Q=p := by
  apply FullSlotPattern.ext
  · change (selfEdges A z).image (pairFiber A z J)=p.pairs
    ext s
    constructor
    · intro hs
      obtain ⟨f,_hf,hf⟩:=Finset.mem_image.mp hs
      rw [emptyMatching_pairFiber D c d hcd p hEmpty M f] at hf
      exact hf ▸ (emptyEdgePair p M.2.1 f).property
    · intro hs
      obtain ⟨f,hf⟩:=(emptyEdgePair_bijective p M.2.1).2 ⟨s,hs⟩
      refine Finset.mem_image.mpr ⟨f,?_,?_⟩
      · exact (mem_selfEdges A z f).mpr (fun b=>emptyMatching_all_auxiliary D c d hcd p hEmpty M (f,b))
      · rw [emptyMatching_pairFiber D c d hcd p hEmpty M f]
        exact congrArg Subtype.val hf
  · rw [hEmpty]
    change blocks A z J=∅
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨v,hv,_⟩:=Finset.mem_image.mp hb
    obtain ⟨hvne,⟨i,hi⟩⟩:=(mem_outsideVertices A z J v).mp hv
    have hvi:oppositeVertex A z J i=v:=(mem_outerFiber A z J v i).mp hi
    exact hvne (hvi.symm.trans (emptyMatching_all_auxiliary D c d hcd p hEmpty M _))

end WP.V5.Stage1.FullJointMatching
