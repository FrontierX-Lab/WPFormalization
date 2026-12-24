import Papers.WP.Proof.Local.CutSlot.Definitions

noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

/-- Both intrinsic sides of a self-edge give exactly two formal labels. -/
def pairFiberEquiv (e : Fin r) (he : e ∈ selfEdges D c) :
    {i : Fin k // i ∈ pairFiber D c lab e} ≃ Fin 2 where
  toFun i := (lab i.val).val.2
  invFun b := ⟨lab.symm ⟨(e,b),(mem_selfEdges D c e).mp he b⟩,by
    simp only [mem_pairFiber,edgeOf,Equiv.apply_symm_apply]⟩
  left_inv i := by
    apply Subtype.ext
    apply lab.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · exact ((mem_pairFiber D c lab e i.val).mp i.property).symm
    · rfl
  right_inv b := by simp only [Equiv.apply_symm_apply]

lemma pairFiber_card (e : Fin r) (he : e ∈ selfEdges D c) : (pairFiber D c lab e).card=2 := by
  have h := Fintype.card_congr (pairFiberEquiv D c lab e he)
  simpa only [Fintype.card_coe,Fintype.card_fin] using h

lemma pairFiber_disjoint (e f : Fin r) (hef : e ≠ f) :
    Disjoint (pairFiber D c lab e) (pairFiber D c lab f) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hef (((mem_pairFiber D c lab e i).mp hi).symm.trans ((mem_pairFiber D c lab f i).mp hj))

lemma outerFiber_disjoint (v w : Fin D.components) (hvw : v ≠ w) :
    Disjoint (outerFiber D c lab v) (outerFiber D c lab w) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hvw (((mem_outerFiber D c lab v i).mp hi).symm.trans ((mem_outerFiber D c lab w i).mp hj))

lemma self_edge_iff (i : Fin k) : edgeOf D c lab i ∈ selfEdges D c ↔ oppositeVertex D c lab i=c := by
  rw [mem_selfEdges]
  constructor
  · intro h
    exact h (lab i).val.2.rev
  · intro h b
    have hp := (lab i).property
    change D.edgeVertex ((lab i).val.1,(lab i).val.2)=c at hp
    generalize heq : (lab i).val.2 = a at hp h
    fin_cases a <;> fin_cases b <;> simp_all [oppositeVertex,edgeOf]

lemma pairFiber_opposite (e : Fin r) (he : e ∈ selfEdges D c) (i : Fin k)
    (hi : i ∈ pairFiber D c lab e) : oppositeVertex D c lab i=c := by
  apply (self_edge_iff D c lab i).mp
  rwa [(mem_pairFiber D c lab e i).mp hi]

end WP.V5.Local.CutSlot
