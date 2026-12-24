import Papers.WP.Proof.Local.TwoRootNominal.Objects

/-! Existing nominal matching and physical slot blocks commute exactly;
these equations identify colours without adding any reconstruction premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoRootNominal
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex WP.V5.SlotMatching WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.TwoRootSplitFunctor
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r)
  (c : Fin D.components) (p : SlotPattern (k1+k2)) (M : NominalMatching D c p)

/-- The complete old matching transports each original slot to the SAME
canonical slot of the independent decoder, including loop orientation. -/
theorem matching_lab_transport (i : Fin (k1+k2)) :
    rootSideEquiv M.2.2.2.val M.2.2.2.property (labOfMatching D c p M i)=
      nominalLab p M.1 M.2.1 M.2.2.1 i:=by
  apply (edgeSideEquiv ((skeleton p).cutData M.1 M.2.1) M.2.2.1 (root p)).injective
  change matchingSideEquiv D c p M (labOfMatching D c p M i)=_
  rw [matchingSideEquiv_lab]
  exact ((edgeSideEquiv ((skeleton p).cutData M.1 M.2.1) M.2.2.1 (root p)).apply_symm_apply _).symm

/-- The two original ordered root blocks, not an undistinguished combined
slot factorial, govern the root colours. -/
theorem matching_side_colour (q : CarrierSide D c) :
    nominalSideColour p M.1 M.2.1 M.2.2.1
      (rootSideEquiv M.2.2.2.val M.2.2.2.property q)=
      if ((labOfMatching D c p M).symm q).val<k1 then 0 else 1:=by
  obtain ⟨i,rfl⟩:=(labOfMatching D c p M).surjective q
  rw [matching_lab_transport]
  simp

end WP.V5.Stage1.TwoRootNominal
