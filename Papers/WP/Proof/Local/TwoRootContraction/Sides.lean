import Papers.WP.Proof.Local.TwoRootContraction.Cut

/-! Exact full selected-side dictionary. Both root colours and every
physical edge/germ survive the auxiliary contraction, including shared seams. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace WP.V5.Stage1.TwoRootContraction
open WP.External WP.V5.Local.CutSlot
variable {n r : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)

def contractSide : CarrierSide D c⊕CarrierSide D d→
    CarrierSide (contractedCut D c d hcd) (contractedRoot D c d hcd)
  | Sum.inl s=>⟨s.val,by
      change contractVertex D c d hcd (D.edgeVertex s.val)=contractedRoot D c d hcd
      rw [s.property,contractVertex_left]⟩
  | Sum.inr s=>⟨s.val,by
      change contractVertex D c d hcd (D.edgeVertex s.val)=contractedRoot D c d hcd
      rw [s.property,contractVertex_right]⟩

/-- The original endpoint recovers its original root colour; there is no
arbitrary choice or loss of the ordered pair. -/
def expandSide (s : CarrierSide (contractedCut D c d hcd) (contractedRoot D c d hcd)) :
    CarrierSide D c⊕CarrierSide D d:=
  if hc : D.edgeVertex s.val=c then Sum.inl ⟨s.val,hc⟩ else
    Sum.inr ⟨s.val,((contractVertex_eq_root_iff D c d hcd (D.edgeVertex s.val)).mp s.property).resolve_left hc⟩

/-- Full physical-side equivalence, not a cardinality-only witness. A seam
between the two roots contributes its TWO differently coloured germs. -/
def sideEquiv : (CarrierSide D c⊕CarrierSide D d)≃
    CarrierSide (contractedCut D c d hcd) (contractedRoot D c d hcd) where
  toFun:=contractSide D c d hcd
  invFun:=expandSide D c d hcd
  left_inv:=by
    rintro (s|s)
    · simp [contractSide,expandSide,s.property]
    · have hn : D.edgeVertex s.val≠c:=by rw [s.property];exact hcd.symm
      simp [contractSide,expandSide,hn]
  right_inv:=by
    intro s
    unfold expandSide
    split_ifs <;> apply Subtype.ext <;> rfl

/-- The literal edge and halfside indices are unchanged by the dictionary. -/
theorem sideEquiv_physical_germ (s : CarrierSide D c⊕CarrierSide D d) :
    (sideEquiv D c d hcd s).val=Sum.elim Subtype.val Subtype.val s:=by
  cases s <;> rfl

/-- Original selected-root labels are recovered by the exact inverse. -/
theorem expandSide_contractSide (s : CarrierSide D c⊕CarrierSide D d) :
    expandSide D c d hcd (contractSide D c d hcd s)=s:=
  (sideEquiv D c d hcd).symm_apply_apply s

/-- A loop in the AUXILIARY root is exactly an original edge whose BOTH
ends belong to the two selected roots. This includes genuine shared seams;
it does not assert that such a seam was a loop at either original root. -/
theorem contracted_internal_edge_iff (e : Fin r) :
    (∀b : Fin 2,(contractedCut D c d hcd).edgeVertex (e,b)=contractedRoot D c d hcd) ↔
      ∀b : Fin 2,D.edgeVertex (e,b)=c ∨ D.edgeVertex (e,b)=d:=by
  exact forall_congr' (fun b=>contractVertex_eq_root_iff D c d hcd (D.edgeVertex (e,b)))

end WP.V5.Stage1.TwoRootContraction
