import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-! Identity rigidity compares two actual marked automorphisms with the same closed fibre. -/

set_option autoImplicit false

open CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

universe u v w

variable {C : Type u} [Category.{v} C] {X S Z : C} (q : X ⟶ S) (z : Z ⟶ X)
    {ι : Type w} (s : ι → (S ⟶ X))

/-- Once a marked first-order automorphism reducing to the identity must
be the identity, two marked first-order automorphisms are determined by their common reduction. -/
theorem actualMarkedFibreAutomorphism_eq_of_identityRigidity
    (hRigid : ∀ a : X ≅ X, a.hom ≫ q = q → z ≫ a.hom = z →
      (∀ i, s i ≫ a.hom = s i) → a.hom = 𝟙 X)
    (a b : X ≅ X) (ha : a.hom ≫ q = q) (hb : b.hom ≫ q = q)
    (hRed : z ≫ a.hom = z ≫ b.hom)
    (hMarkA : ∀ i, s i ≫ a.hom = s i) (hMarkB : ∀ i, s i ≫ b.hom = s i) :
    a = b := by
  let c := a ≪≫ b.symm
  have hBaseInv : b.inv ≫ q = q := by
    apply (cancel_epi b.hom).mp
    rw [Iso.hom_inv_id_assoc, hb]
  have hBase : c.hom ≫ q = q := by
    change (a.hom ≫ b.inv) ≫ q = q
    rw [Category.assoc, hBaseInv, ha]
  have hClosed : z ≫ c.hom = z := by
    change z ≫ a.hom ≫ b.inv = z
    rw [← Category.assoc, hRed, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hMarks (i : ι) : s i ≫ c.hom = s i := by
    change s i ≫ a.hom ≫ b.inv = s i
    calc
      s i ≫ a.hom ≫ b.inv = (s i ≫ a.hom) ≫ b.inv := (Category.assoc _ _ _).symm
      _ = (s i ≫ b.hom) ≫ b.inv := by rw [hMarkA, hMarkB]
      _ = s i := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hc := hRigid c hBase hClosed hMarks
  apply Iso.ext
  calc
    a.hom = c.hom ≫ b.hom := by
      change a.hom = (a.hom ≫ b.inv) ≫ b.hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = b.hom := by rw [hc, Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves
