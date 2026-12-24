import Papers.WP.Proof.Local.CutSlot.Definitions

noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

/-- Labels act on the COMPLETE actual side set, retaining two distinct formal
germs even when they project to the same ambient curve. -/
def labelPermutationEquiv : (Fin k ≃ CarrierSide D c) ≃ Equiv.Perm (Fin k) :=
  Equiv.equivCongr (Equiv.refl (Fin k)) lab.symm

lemma relabelling_injective : Function.Injective (fun sigma : Equiv.Perm (Fin k) => sigma.trans lab) := by
  intro sigma tau he
  apply Equiv.ext
  intro i
  apply lab.injective
  exact congrArg (fun e : Fin k ≃ CarrierSide D c => e i) he

lemma unique_relabelling (other : Fin k ≃ CarrierSide D c) :
    ∃! sigma : Equiv.Perm (Fin k), sigma.trans lab=other := by
  refine ⟨other.trans lab.symm,?_,?_⟩
  · apply Equiv.ext
    intro i
    exact lab.apply_symm_apply (other i)
  · intro sigma hs
    apply relabelling_injective D c lab
    change sigma.trans lab=(other.trans lab.symm).trans lab
    rw [hs]
    apply Equiv.ext
    intro i
    exact (lab.apply_symm_apply (other i)).symm

include lab

/-- Exactly k! physical slot labellings. This cardinal statement alone makes
no claim about the separate actual orbifold/kernel measure factors. -/
lemma physical_labellings_card : Fintype.card (Fin k ≃ CarrierSide D c)=Nat.factorial k := by
  rw [Fintype.card_congr (labelPermutationEquiv D c lab),Fintype.card_perm,Fintype.card_fin]

end WP.V5.Local.CutSlot
