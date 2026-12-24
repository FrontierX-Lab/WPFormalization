import Papers.WP.Proof.Combinatorics.CarrierCut.Euler
import Papers.WP.Proof.Local.CutSlot.Labellings

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CarrierCut
open WP.External WP.V5.Local.CutSlot
variable {n r : ℕ} (D : MulticurveCutData n r)

/-- The two separate root side sets partition the actual selected side set.
Seams between the roots retain two different sides and root ownership. -/
def twoRootSides (c1 c2 : Fin D.components) (hne : c1 ≠ c2) :
    (CarrierSide D c1 ⊕ CarrierSide D c2) ≃
      {q : Fin r × Fin 2 // D.edgeVertex q ∈ ({c1,c2} : Finset (Fin D.components))} where
  toFun q := match q with
    | Sum.inl a => ⟨a.val,by simp only [Finset.mem_insert,Finset.mem_singleton]; exact Or.inl a.property⟩
    | Sum.inr a => ⟨a.val,by simp only [Finset.mem_insert,Finset.mem_singleton]; exact Or.inr a.property⟩
  invFun q := if h : D.edgeVertex q.val=c1 then Sum.inl ⟨q.val,h⟩ else
    Sum.inr ⟨q.val,by
      have hp := q.property
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      exact hp.resolve_left h⟩
  left_inv q := by
    cases q with
    | inl a =>
      dsimp only
      split_ifs with h
      · rfl
      · exact False.elim (h a.property)
    | inr a =>
      dsimp only
      split_ifs with h
      · exact False.elim (hne (h.symm.trans a.property))
      · rfl
  right_inv q := by
    dsimp only
    split_ifs <;> rfl

/-- Complete source slot labels for ordered roots are built from the TWO
original complete label groups. This adds no label/edge completeness premise. -/
def twoRootLabelling {k1 k2 : ℕ} (c1 c2 : Fin D.components) (hne : c1 ≠ c2)
    (lab1 : Fin k1 ≃ CarrierSide D c1) (lab2 : Fin k2 ≃ CarrierSide D c2) :
    Fin (k1+k2) ≃ {q : Fin r × Fin 2 // D.edgeVertex q ∈ ({c1,c2} : Finset (Fin D.components))} :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr lab1 lab2).trans (twoRootSides D c1 c2 hne))

lemma two_root_slot_count {k1 k2 : ℕ} (c1 c2 : Fin D.components) (hne : c1 ≠ c2)
    (lab1 : Fin k1 ≃ CarrierSide D c1) (lab2 : Fin k2 ≃ CarrierSide D c2) :
    carrierSlots D {c1,c2}=k1+k2 := by
  have h := Fintype.card_congr (twoRootLabelling D c1 c2 hne lab1 lab2)
  simpa only [carrierSlots,Fintype.card_fin,Fintype.card_subtype] using h.symm

/-- Exactly k1! k2! independent physical label choices for the ordered roots.
There is no root-exchange quotient. This does not identify a WP orbifold factor. -/
lemma ordered_root_labellings_card {k1 k2 : ℕ} (c1 c2 : Fin D.components)
    (lab1 : Fin k1 ≃ CarrierSide D c1) (lab2 : Fin k2 ≃ CarrierSide D c2) :
    Fintype.card ((Fin k1 ≃ CarrierSide D c1) × (Fin k2 ≃ CarrierSide D c2))=
      k1.factorial*k2.factorial := by
  rw [Fintype.card_prod,physical_labellings_card D c1 lab1,physical_labellings_card D c2 lab2]

end WP.V5.Stage1.CarrierCut
