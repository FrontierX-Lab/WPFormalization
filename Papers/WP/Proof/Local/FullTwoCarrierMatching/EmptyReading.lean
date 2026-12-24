import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyMatching
import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyFibers
import Papers.WP.Proof.Local.FullTwoCarrierMatching.JointPatterns

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.TwoRootSplitFunctor
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)(M:EmptyMatching D c d p hEmpty)
local notation "I"=>Subtype.val (Sigma.snd (Sigma.snd M))
local notation "L"=>emptyPhysicalFirst D c d p hEmpty M
local notation "Q"=>emptyPhysicalSecond D c d p hEmpty M
local notation "J"=>combinedLab D c d hcd L Q
local notation "N"=>@emptyGermSlotEquiv r k1 k2 p hEmpty (Sigma.fst (Sigma.snd M))

include M

/-- Every decoded original vertex is one of the ordered roots. -/
theorem emptyMatching_all_roots (v:Fin D.components):v=c∨v=d := by
  have hv:((I).vertexEquiv v).val<2:=((I).vertexEquiv v).isLt
  by_cases h:((I).vertexEquiv v).val=0
  · left
    apply (I).vertexEquiv.injective
    exact (Fin.ext h).trans M.2.2.property.1.symm
  · right
    apply (I).vertexEquiv.injective
    exact (Fin.ext (by omega:((I).vertexEquiv v).val=1)).trans M.2.2.property.2.symm

/-- The actual two-root labelling is exactly the whole decoder germ map,
including both orientations of every shared seam. -/
theorem emptyMatching_combined_germ (i:Fin (k1+k2)):
    (I).halfEdgeEquiv (J i).val=(N).symm i := by
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · rw [combinedLab_left_germ]
    have h:=congrArg Subtype.val (emptyPhysicalFirst_transport D c d p hEmpty M a)
    exact h
  · rw [combinedLab_right_germ]
    have h:=congrArg Subtype.val (emptyPhysicalSecond_transport D c d p hEmpty M a)
    exact h

/-- Physical edge numbers are retained, not merely equinumerous. -/
theorem emptyMatching_edge_coordinate (i:Fin (k1+k2)):
    (J i).val.1=((N).symm i).1 := by
  have h:=congrArg Prod.fst (emptyMatching_combined_germ D c d hcd p hEmpty M i)
  exact h

/-- The decoder's stored pair is precisely the original actual edge fibre. -/
theorem emptyMatching_pairFiber (f:Fin r):
    pairFiber (contractedCut D c d hcd) (contractedRoot D c d hcd) J f=
      (emptyEdgePair p M.2.1 f).val := by
  ext i
  rw [mem_pairFiber]
  change (J i).val.1=f↔_
  rw [emptyMatching_edge_coordinate D c d hcd p hEmpty M i]
  exact empty_inverse_edge_iff p hEmpty (Sigma.fst (Sigma.snd M)) f i

end WP.V5.Stage1.FullJointMatching
