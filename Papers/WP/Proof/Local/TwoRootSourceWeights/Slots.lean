import Papers.WP.Proof.Local.TwoRootJointMatching.Labels

/-! Reindex the SAME original physical length vector through the genuine
joint matching. Both root blocks share one canonical physical edge array. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.PairSourceWeight
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.SlotMatching WP.V5.Stage1.JointMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.TwoRootSplitFunctor
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components)
  (p : SlotPattern (k1+k2)) (M : NormalMatching D c d p)

/-- The complete first source slot has the original physical edge name. -/
theorem first_slot_edge (i : Fin k1) :
    M.2.2.1 (edgeOf D c (firstPhysicalLab D c d p M) i)=
      (labData p M.1 M.2.1 (Fin.castAdd k2 i)).val.1:=by
  have h:=congrArg Subtype.val (firstPhysicalLab_transport D c d p M i)
  rw [rootSideEquiv_val,firstRootLab_germ] at h
  have e:=congrArg (fun q : Fin r×Fin 2=>(halfSideEquiv M.2.2.1 q).1) h
  change M.2.2.1 (edgeOf D c (firstPhysicalLab D c d p M) i)=_ at e
  have t : (edgeSideEquiv ((skeleton p).cutData M.1 M.2.1) M.2.2.1 (root p))
      (nominalLab p M.1 M.2.1 M.2.2.1 (Fin.castAdd k2 i))=labData p M.1 M.2.1 (Fin.castAdd k2 i):=
    (edgeSideEquiv ((skeleton p).cutData M.1 M.2.1) M.2.2.1 (root p)).apply_symm_apply _
  exact e.trans (congrArg (fun q=>q.val.1) t)

/-- The complete second source slot retains its OWN block and the SAME
edge array; a shared seam is not assigned an independent coordinate. -/
theorem second_slot_edge (i : Fin k2) :
    M.2.2.1 (edgeOf D d (secondPhysicalLab D c d p M) i)=
      (labData p M.1 M.2.1 (Fin.natAdd k1 i)).val.1:=by
  have h:=congrArg Subtype.val (secondPhysicalLab_transport D c d p M i)
  rw [rootSideEquiv_val,secondRootLab_germ] at h
  have e:=congrArg (fun q : Fin r×Fin 2=>(halfSideEquiv M.2.2.1 q).1) h
  change M.2.2.1 (edgeOf D d (secondPhysicalLab D c d p M) i)=_ at e
  have t : (edgeSideEquiv ((skeleton p).cutData M.1 M.2.1) M.2.2.1 (root p))
      (nominalLab p M.1 M.2.1 M.2.2.1 (Fin.natAdd k1 i))=labData p M.1 M.2.1 (Fin.natAdd k1 i):=
    (edgeSideEquiv ((skeleton p).cutData M.1 M.2.1) M.2.2.1 (root p)).apply_symm_apply _
  exact e.trans (congrArg (fun q=>q.val.1) t)

end WP.V5.Stage1.PairSourceWeight
