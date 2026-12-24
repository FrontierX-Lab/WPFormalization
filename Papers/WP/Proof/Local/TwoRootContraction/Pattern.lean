import Papers.WP.Proof.Local.TwoRootContraction.Exterior

/-! ONE combined actual slot pattern with the original two root colours.
It does not multiply two independent patterns or identify actual carriers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace WP.V5.Stage1.TwoRootContraction
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SlotQuotient
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)
  (labc : Fin k1≃CarrierSide D c) (labd : Fin k2≃CarrierSide D d)

/-- A complete labelling of the SAME physical selected sides. The first k1
slots retain root0, the last k2 retain root1, and shared seams keep both germs. -/
def combinedLab : Fin (k1+k2)≃CarrierSide (contractedCut D c d hcd) (contractedRoot D c d hcd):=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr labc labd).trans (sideEquiv D c d hcd))

@[simp] theorem combinedLab_left_germ (i : Fin k1) :
    (combinedLab D c d hcd labc labd (Fin.castAdd k2 i)).val=(labc i).val:=by
  dsimp only [combinedLab,Equiv.trans_apply]
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem combinedLab_right_germ (i : Fin k2) :
    (combinedLab D c d hcd labc labd (Fin.natAdd k1 i)).val=(labd i).val:=by
  dsimp only [combinedLab,Equiv.trans_apply]
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The original physical endpoint recovers the original root colour from
its literal slot block. This is an actual equation, not an assumed flag. -/
theorem combinedLab_root_colour (i : Fin (k1+k2)) :
    D.edgeVertex (combinedLab D c d hcd labc labd i).val=c ↔ i.val<k1:=by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [combinedLab_left_germ,(labc j).property]
    exact iff_of_true rfl j.isLt
  · rw [combinedLab_right_germ,(labd j).property]
    apply iff_of_false hcd.symm
    simp only [Fin.val_natAdd]
    omega

/-- One genuine global pattern, using the existing actual incidence
constructor on the auxiliary finite contraction. Shared seams are paired
cross-colour slots. Actual source genus is NOT changed or geometrized here. -/
def twoRootPattern
    (he : HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd)) : SlotPattern (k1+k2):=
  actualPattern (contractedCut D c d hcd) (contractedRoot D c d hcd) he (combinedLab D c d hcd labc labd)

/-- Exact reconstruction of the ordered original side labellings from the
combined one, preserving the two independent factorial actions. -/
theorem combinedLab_recovers_roots (i : Fin k1) (j : Fin k2) :
    (sideEquiv D c d hcd).symm (combinedLab D c d hcd labc labd (Fin.castAdd k2 i))=Sum.inl (labc i) ∧
    (sideEquiv D c d hcd).symm (combinedLab D c d hcd labc labd (Fin.natAdd k1 j))=Sum.inr (labd j):=by
  constructor
  · change (sideEquiv D c d hcd).symm
      (sideEquiv D c d hcd ((Equiv.sumCongr labc labd) (finSumFinEquiv.symm (Fin.castAdd k2 i))))=_
    rw [Equiv.symm_apply_apply,finSumFinEquiv_symm_apply_castAdd]
    rfl
  · change (sideEquiv D c d hcd).symm
      (sideEquiv D c d hcd ((Equiv.sumCongr labc labd) (finSumFinEquiv.symm (Fin.natAdd k1 j))))=_
    rw [Equiv.symm_apply_apply,finSumFinEquiv_symm_apply_natAdd]
    rfl

end WP.V5.Stage1.TwoRootContraction
