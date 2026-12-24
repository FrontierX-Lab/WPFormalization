import Papers.WP.Proof.Local.TwoRootSlots.Exterior

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.PairSlots
open WP.External WP.V5.Local.CutSlot WP.V5.SlotQuotient
open scoped Classical
variable {n r k m : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components)

/-- Actual physical half-sides at c whose opposite endpoint is d. -/
abbrev SharedHalfSides := {q : CarrierSide D c //D.edgeVertex (q.val.1,q.val.2.rev)=d}

/-- Reversal pairs the TWO physical germs of each actual shared seam.
This is the original edge/half-side involution, not a matching-count field. -/
def reverseSharedSideEquiv : SharedHalfSides D c d≃SharedHalfSides D d c where
  toFun q:=⟨⟨(q.val.val.1,q.val.val.2.rev),q.property⟩,by
    change D.edgeVertex (q.val.val.1,q.val.val.2.rev.rev)=c
    simpa only [Fin.rev_rev] using q.val.property⟩
  invFun q:=⟨⟨(q.val.val.1,q.val.val.2.rev),q.property⟩,by
    change D.edgeVertex (q.val.val.1,q.val.val.2.rev.rev)=d
    simpa only [Fin.rev_rev] using q.val.property⟩
  left_inv q:=by
    apply Subtype.ext
    apply Subtype.ext
    simp only [Fin.rev_rev]
  right_inv q:=by
    apply Subtype.ext
    apply Subtype.ext
    simp only [Fin.rev_rev]

/-- The complete physical labelling restricts to the TRUE other-root block. -/
def labelSharedSideEquiv (lab : Fin k≃CarrierSide D c) :
    {i : Fin k //oppositeVertex D c lab i=d}≃SharedHalfSides D c d:=
  Equiv.subtypeEquiv lab (fun _=>Iff.rfl)

/-- Two complete root-side labellings have a canonical compatible seam
bijection, retaining original edge identity and opposite physical germs. -/
def mutualSlotEquiv (labC : Fin k≃CarrierSide D c) (labD : Fin m≃CarrierSide D d) :
    {i : Fin k //oppositeVertex D c labC i=d}≃
      {i : Fin m //oppositeVertex D d labD i=c}:=
  (labelSharedSideEquiv D c d labC).trans
    ((reverseSharedSideEquiv D c d).trans (labelSharedSideEquiv D d c labD).symm)

/-- The matched labels are precisely the TWO sides of the SAME original
edge. The general c=d specialization retains the two self-loop germs too. -/
theorem mutualSlotEquiv_physical_side
    (labC : Fin k≃CarrierSide D c) (labD : Fin m≃CarrierSide D d)
    (i : {i : Fin k //oppositeVertex D c labC i=d}) :
    (labD (mutualSlotEquiv D c d labC labD i).val).val=
      ((labC i.val).val.1,(labC i.val).val.2.rev):=by
  let q : CarrierSide D d:=⟨((labC i.val).val.1,(labC i.val).val.2.rev),i.property⟩
  change (labD (labD.symm q)).val=q.val
  exact congrArg Subtype.val (labD.apply_symm_apply q)

theorem mutualSlotEquiv_edge
    (labC : Fin k≃CarrierSide D c) (labD : Fin m≃CarrierSide D d)
    (i : {i : Fin k //oppositeVertex D c labC i=d}) :
    edgeOf D c labC i.val=edgeOf D d labD (mutualSlotEquiv D c d labC labD i).val:=by
  exact (congrArg Prod.fst (mutualSlotEquiv_physical_side D c d labC labD i)).symm

/-- The actual two other-root blocks have exactly equal cardinalities. -/
theorem mutual_root_slot_card
    (labC : Fin k≃CarrierSide D c) (labD : Fin m≃CarrierSide D d) :
    Fintype.card {i : Fin k //oppositeVertex D c labC i=d}=
      Fintype.card {i : Fin m //oppositeVertex D d labD i=c}:=
  Fintype.card_congr (mutualSlotEquiv D c d labC labD)

/-- For DISTINCT roots, a shared-side slot is not a root self-edge. -/
theorem mutualSlot_not_self_edge (hcd : c≠d) (labC : Fin k≃CarrierSide D c)
    (i : {i : Fin k //oppositeVertex D c labC i=d}) :
    edgeOf D c labC i.val∉selfEdges D c:=by
  intro hm
  have hh:=(mem_selfEdges D c _).mp hm (labC i.val).val.2.rev
  exact hcd (hh.symm.trans i.property)

end WP.V5.Stage1.PairSlots
