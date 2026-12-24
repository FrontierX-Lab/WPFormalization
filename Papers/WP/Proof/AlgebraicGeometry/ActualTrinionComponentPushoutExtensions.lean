import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies

/-! A marked component automorphism extends through the actual pushout
with the rest of the curve when it fixes the schematic intersection. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem compose_inverse_of_fixed {A X : Scheme.{0}} (i : A ⟶ X) (e : X ≅ X)
    (he : i ≫ e.hom = i) : i ≫ e.inv = i := calc
  i ≫ e.inv = (i ≫ e.hom) ≫ e.inv := congrArg (· ≫ e.inv) he.symm
  _ = i := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Extend an automorphism by the identity on the other part of an actual
scheme pushout. Its restrictions to the component and all original marks
are retained as morphisms of schemes. -/
theorem exists_markedFamilyAutomorphism_of_componentPushout {S W A B X : Scheme.{0}} {n : ℕ}
    (i : W ⟶ A) (k : W ⟶ B) (j : A ⟶ X) (l : B ⟶ X) (square : IsPushout i k j l)
    (q : X ⟶ S) (s : Fin n → (S ⟶ X)) (e : A ≅ A)
    (heOver : e.hom ≫ j ≫ q = j ≫ q) (heFixed : i ≫ e.hom = i)
    (hMarks : ∀ m, (∃ t : S ⟶ A, t ≫ j = s m ∧ t ≫ e.hom = t) ∨
      ∃ t : S ⟶ B, t ≫ l = s m) :
    ∃ a : MarkedFamilyIso q q s s, j ≫ a.iso.hom = e.hom ≫ j := by
  have h (g : A ⟶ A) (hg : i ≫ g = i) : i ≫ (g ≫ j) = k ≫ l := by
    rw [← Category.assoc, hg, square.w]
  let hom := square.desc (e.hom ≫ j) l (h e.hom heFixed)
  let inv := square.desc (e.inv ≫ j) l (h e.inv (compose_inverse_of_fixed i e heFixed))
  have hHom : j ≫ hom = e.hom ≫ j := square.inl_desc _ _ _
  have hInv : j ≫ inv = e.inv ≫ j := square.inl_desc _ _ _
  have hOtherHom : l ≫ hom = l := square.inr_desc _ _ _
  have hOtherInv : l ≫ inv = l := square.inr_desc _ _ _
  let a : X ≅ X := {
    hom := hom
    inv := inv
    hom_inv_id := by
      apply square.hom_ext
      · rw [← Category.assoc, hHom, Category.assoc, hInv, e.hom_inv_id_assoc, Category.comp_id]
      · rw [← Category.assoc, hOtherHom, hOtherInv, Category.comp_id]
    inv_hom_id := by
      apply square.hom_ext
      · rw [← Category.assoc, hInv, Category.assoc, hHom, e.inv_hom_id_assoc, Category.comp_id]
      · rw [← Category.assoc, hOtherInv, hOtherHom, Category.comp_id] }
  refine ⟨⟨a, ?_, ?_⟩, hHom⟩
  · change hom ≫ q = q
    apply square.hom_ext
    · rw [← Category.assoc, hHom, Category.assoc, heOver]
    · rw [← Category.assoc, hOtherHom]
  · intro m
    change s m ≫ hom = s m
    rcases hMarks m with ⟨t, ht, htFixed⟩ | ⟨t, ht⟩
    · rw [← ht, Category.assoc, hHom, ← Category.assoc, htFixed]
    · rw [← ht, Category.assoc, hOtherHom]

end WP.AlgebraicGeometry.MarkedCurves
