import Papers.WP.Proof.Local.TwoRootNominal.Colours
import Papers.WP.Proof.Local.TwoRootContraction.Pattern
import Papers.WP.Proof.Local.TwoRootSplit.Restore

/-! The normal finite two-root slot colouring is genuinely the colouring
of the original descriptor. Original cusp labels are never merged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoRootNominal
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.TwoRootSplit
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)
  (labc : Fin k1≃CarrierSide D c) (labd : Fin k2≃CarrierSide D d)

theorem actual_side_colour_slot
    (q : CarrierSide (contractedCut D c d hcd) (contractedRoot D c d hcd)) :
    actualSideColour D c d hcd q=
      if ((combinedLab D c d hcd labc labd).symm q).val<k1 then 0 else 1:=by
  obtain ⟨i,rfl⟩:=(combinedLab D c d hcd labc labd).surjective q
  simp only [Equiv.symm_apply_apply,actualSideColour]
  simp only [combinedLab_root_colour D c d hcd labc labd i]

end WP.V5.Stage1.TwoRootNominal
