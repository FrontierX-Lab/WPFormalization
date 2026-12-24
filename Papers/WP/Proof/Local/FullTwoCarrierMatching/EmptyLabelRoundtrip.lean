import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyForward

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (hRoots:∀v:Fin D.components,v=c∨v=d)
 (L:Fin k1≃CarrierSide D c)(Q:Fin k2≃CarrierSide D d)
 (hEmpty:(completeJointPattern D c d hcd L Q).blocks=∅)
local notation "p"=>completeJointPattern D c d hcd L Q
local notation "e"=>emptyActualEdgeLab D c d hcd hRoots L Q
local notation "N"=>@emptyGermSlotEquiv r k1 k2 p hEmpty e
local notation "I"=>emptyDecoderToActual D c d hcd hRoots L Q hEmpty
local notation "J"=>combinedLab D c d hcd L Q

/-- Every reconstructed oriented germ is exactly the original physical one. -/
theorem emptyForward_slot (i:Fin (k1+k2)):
    (I).halfEdgeEquiv ((N).symm i)=(J i).val := by
  have h:=empty_original_germ_coordinate D c d hcd hRoots L Q hEmpty ((N).symm i).1 ((N).symm i).2
  calc
    (I).halfEdgeEquiv ((N).symm i)=(J (N ((N).symm i))).val:=h.symm
    _=(J i).val:=congrArg (fun i=>(J i).val) ((N).apply_symm_apply i)

/-- No ordering or orientation is lost on the FIRST root. -/
theorem emptyForward_first:
    emptyPhysicalFirst D c d p hEmpty (emptyForward D c d hcd hRoots L Q hEmpty)=L := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change (I).halfEdgeEquiv ((N).symm (Fin.castAdd k2 i))=(L i).val
  exact (emptyForward_slot D c d hcd hRoots L Q hEmpty _).trans
    (combinedLab_left_germ D c d hcd L Q i)

/-- No ordering or orientation is lost on the SECOND root. -/
theorem emptyForward_second:
    emptyPhysicalSecond D c d p hEmpty (emptyForward D c d hcd hRoots L Q hEmpty)=Q := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change (I).halfEdgeEquiv ((N).symm (Fin.natAdd k1 i))=(Q i).val
  exact (emptyForward_slot D c d hcd hRoots L Q hEmpty _).trans
    (combinedLab_right_germ D c d hcd L Q i)

end WP.V5.Stage1.FullJointMatching
