import Papers.WP.Proof.Local.TwoRootJointMatching.Forward

/-! BOTH original physical root labellings are recovered from the joint
matching, proving a genuine left inverse before any weighted sum or WP use. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.SlotMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.TwoRootSplitFunctor WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)
  (labc : Fin k1≃CarrierSide D c) (labd : Fin k2≃CarrierSide D d)
  (he : WP.V5.SlotQuotient.HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd))
  (hConn : D.ConnectedWithin Finset.univ)
  (hCover : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c ∨ D.edgeVertex (e,b)=d)
local notation "E"=>contractedCut D c d hcd
local notation "w"=>contractedRoot D c d hcd
local notation "p"=>twoRootPattern D c d hcd labc labd he
local notation "M"=>contractedMatching D c d hcd labc labd he hConn hCover
local notation "I"=>reconstructionIsomorphism D c d hcd labc labd he hConn hCover
local notation "J"=>jointMatchingOfLabs D c d hcd labc labd he hConn hCover

theorem reconstruction_halfEdge_eq (q : Fin r×Fin 2) :
    (I).halfEdgeEquiv q=M.2.2.2.val.halfEdgeEquiv q:=by
  change (q.1,if false ^^ M.2.2.2.val.flip q.1 then q.2.rev else q.2)=
    (q.1,if M.2.2.2.val.flip q.1 then q.2.rev else q.2)
  cases M.2.2.2.val.flip q.1 <;> rfl

theorem actual_first_lab_transport (i : Fin k1) :
    rootSideEquiv (J).2.2.2.2.val (J).2.2.2.2.property.1 (labc i)=
      firstRootLab p (J).1 (J).2.1 (J).2.2.1 (D.genus c) (D.genus d) (J).2.2.2.1 i:=by
  apply Subtype.ext
  change (I).halfEdgeEquiv (labc i).val=(nominalLab p M.1 M.2.1 M.2.2.1 (Fin.castAdd k2 i)).val
  rw [reconstruction_halfEdge_eq]
  have h:=matching_lab_transport E w p M (Fin.castAdd k2 i)
  rw [contracted_matching_lab D c d hcd labc labd he hConn hCover] at h
  simpa only [rootSideEquiv_val,combinedLab_left_germ] using congrArg Subtype.val h

theorem actual_second_lab_transport (i : Fin k2) :
    rootSideEquiv (J).2.2.2.2.val (J).2.2.2.2.property.2.1 (labd i)=
      secondRootLab p (J).1 (J).2.1 (J).2.2.1 (D.genus c) (D.genus d) (J).2.2.2.1 i:=by
  apply Subtype.ext
  change (I).halfEdgeEquiv (labd i).val=(nominalLab p M.1 M.2.1 M.2.2.1 (Fin.natAdd k1 i)).val
  rw [reconstruction_halfEdge_eq]
  have h:=matching_lab_transport E w p M (Fin.natAdd k1 i)
  rw [contracted_matching_lab D c d hcd labc labd he hConn hCover] at h
  simpa only [rootSideEquiv_val,combinedLab_right_germ] using congrArg Subtype.val h

/-- Exact original first-root physical labels, including seam orientation. -/
theorem first_lab_roundtrip : firstPhysicalLab D c d p J=labc:=by
  apply Equiv.ext
  intro i
  apply (rootSideEquiv (J).2.2.2.2.val (J).2.2.2.2.property.1).injective
  exact (firstPhysicalLab_transport D c d p J i).trans
    (actual_first_lab_transport D c d hcd labc labd he hConn hCover i).symm

/-- Exact original second-root physical labels, independently of the first. -/
theorem second_lab_roundtrip : secondPhysicalLab D c d p J=labd:=by
  apply Equiv.ext
  intro i
  apply (rootSideEquiv (J).2.2.2.2.val (J).2.2.2.2.property.2.1).injective
  exact (secondPhysicalLab_transport D c d p J i).trans
    (actual_second_lab_transport D c d hcd labc labd he hConn hCover i).symm

/-- A genuine inverse on the forward image in the ONE joint nominal space. -/
theorem physical_labels_roundtrip :
    physicalLabels D c d (allJointMatchingOfLabs D c d hcd labc labd he hConn hCover)=(labc,labd):=by
  apply Prod.ext
  · exact first_lab_roundtrip D c d hcd labc labd he hConn hCover
  · exact second_lab_roundtrip D c d hcd labc labd he hConn hCover

end WP.V5.Stage1.JointMatching
