import Papers.WP.Proof.Local.TwoRootJointMatching.Objects

/-! A whole joint matching reads BOTH complete original physical root
labellings, retaining root order and both germs of shared seams. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootSplitFunctor
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r)
  (c d : Fin D.components) (p : SlotPattern (k1+k2)) (M : NormalMatching D c d p)

def firstPhysicalLab : Fin k1≃CarrierSide D c:=
  (firstRootLab p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) M.2.2.2.1).trans
    (rootSideEquiv M.2.2.2.2.val M.2.2.2.2.property.1).symm

def secondPhysicalLab : Fin k2≃CarrierSide D d:=
  (secondRootLab p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) M.2.2.2.1).trans
    (rootSideEquiv M.2.2.2.2.val M.2.2.2.2.property.2.1).symm

theorem firstPhysicalLab_transport (i : Fin k1) :
    rootSideEquiv M.2.2.2.2.val M.2.2.2.2.property.1 (firstPhysicalLab D c d p M i)=
      firstRootLab p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) M.2.2.2.1 i:=
  (rootSideEquiv M.2.2.2.2.val M.2.2.2.2.property.1).apply_symm_apply _

theorem secondPhysicalLab_transport (i : Fin k2) :
    rootSideEquiv M.2.2.2.2.val M.2.2.2.2.property.2.1 (secondPhysicalLab D c d p M i)=
      secondRootLab p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) M.2.2.2.1 i:=
  (rootSideEquiv M.2.2.2.2.val M.2.2.2.2.property.2.1).apply_symm_apply _

/-- ONE inverse function on the whole pattern universe; no assumed inverse
property. The actual forward caller will prove its left inverse. -/
def physicalLabels (M : Σp : SlotPattern (k1+k2),NormalMatching D c d p) :
    (Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d):=
  (firstPhysicalLab D c d M.1 M.2,secondPhysicalLab D c d M.1 M.2)

end WP.V5.Stage1.JointMatching
