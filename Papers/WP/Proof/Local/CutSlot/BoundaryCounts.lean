import Papers.WP.Proof.Local.CutSlot.Counts

noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

lemma other_end_at_carrier
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (v : Fin D.components) (hv : v ≠ c) (e : Fin r) (b : Fin 2)
    (hb : D.edgeVertex (e,b)=v) : D.edgeVertex (e,b.rev)=c := by
  obtain ⟨d,hd⟩ := hStar e
  fin_cases b <;> fin_cases d
  · exact False.elim (hv (hb.symm.trans hd))
  · exact hd
  · exact hd
  · exact False.elim (hv (hb.symm.trans hd))

/-- At an actual outside vertex every incident side is the unique opposite
side of a carrier slot; self-edges at that vertex are excluded by the star
property and its being distinct from the carrier. -/
def outsideSideEquiv
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (v : Fin D.components) (hv : v ≠ c) :
    CarrierSide D v ≃ {i // i ∈ outerFiber D c lab v} where
  toFun q := ⟨lab.symm ⟨(q.val.1,q.val.2.rev),other_end_at_carrier D c hStar v hv _ _ q.property⟩,by
    apply (mem_outerFiber D c lab v _).mpr
    simp only [oppositeVertex,Equiv.apply_symm_apply,Fin.rev_rev]
    exact q.property⟩
  invFun i := ⟨((lab i.val).val.1,(lab i.val).val.2.rev),
    (mem_outerFiber D c lab v i.val).mp i.property⟩
  left_inv q := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply,Fin.rev_rev]
  right_inv i := by
    apply Subtype.ext
    apply lab.injective
    simp only [Equiv.apply_symm_apply,Fin.rev_rev]

lemma outside_boundaryCount
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (v : Fin D.components) (hv : v ≠ c) :
    D.boundaryCount v=cuspCount D v+(outerFiber D c lab v).card := by
  change Fintype.card (_ ⊕ _)=_
  rw [Fintype.card_sum,←cuspCount_eq]
  rw [Fintype.card_congr (outsideSideEquiv D c lab hStar v hv),Fintype.card_coe]

include lab in
lemma carrier_boundaryCount : D.boundaryCount c=cuspCount D c+k := by
  change Fintype.card (_ ⊕ _)=_
  rw [Fintype.card_sum,←cuspCount_eq,Fintype.card_congr lab.symm,Fintype.card_fin]

end WP.V5.Local.CutSlot
