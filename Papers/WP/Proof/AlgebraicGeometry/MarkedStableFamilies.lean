import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange
import Mathlib.CategoryTheory.Groupoid
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The groupoid of actual stable marked curve families over one scheme. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An isomorphism over the base that fixes the ordered sections. -/
structure MarkedFamilyIso {S X Y : Scheme.{0}} {n : ℕ}
    (p : X ⟶ S) (q : Y ⟶ S) (s : Fin n → (S ⟶ X)) (t : Fin n → (S ⟶ Y)) where
  iso : X ≅ Y
  hom_over : iso.hom ≫ q = p
  marks : ∀ i, s i ≫ iso.hom = t i

namespace MarkedFamilyIso

variable {S X Y Z : Scheme.{0}} {n : ℕ}
  {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
  {s : Fin n → (S ⟶ X)} {t : Fin n → (S ⟶ Y)} {v : Fin n → (S ⟶ Z)}

protected def refl (p : X ⟶ S) (s : Fin n → (S ⟶ X)) : MarkedFamilyIso p p s s :=
  ⟨Iso.refl _, by simp, by simp⟩

protected def trans (f : MarkedFamilyIso p q s t) (g : MarkedFamilyIso q r t v) :
    MarkedFamilyIso p r s v where
  iso := f.iso.trans g.iso
  hom_over := by simp only [Iso.trans_hom, Category.assoc, g.hom_over, f.hom_over]
  marks i := by rw [Iso.trans_hom, ← Category.assoc, f.marks, g.marks]

protected def symm (f : MarkedFamilyIso p q s t) : MarkedFamilyIso q p t s where
  iso := f.iso.symm
  hom_over := calc
    f.iso.inv ≫ p = f.iso.inv ≫ (f.iso.hom ≫ q) := congrArg (f.iso.inv ≫ ·) f.hom_over.symm
    _ = q := by rw [← Category.assoc, f.iso.inv_hom_id, Category.id_comp]
  marks i := by rw [Iso.symm_hom, ← f.marks, Category.assoc, f.iso.hom_inv_id, Category.comp_id]

@[ext] theorem ext_iso {f g : MarkedFamilyIso p q s t} (h : f.iso = g.iso) : f = g := by
  cases f
  cases g
  cases h
  rfl

end MarkedFamilyIso

/-- Sections on the actual Cartesian fibre, in the original order. -/
def fibreMarks {S : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    Fin n → (Spec (CommRingCat.of K) ⟶ pullback F.projection y) :=
  fun i => pullback.lift (y ≫ F.marks i) (𝟙 _) (by
    rw [Category.assoc, F.section_eq, Category.comp_id, Category.id_comp])

/-- Stability on the geometric fibres of the actual pointed prestable family. -/
def HasFiniteGeometricAutomorphisms {S : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
    Finite (MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
      (fibreMarks F y) (fibreMarks F y))

structure StableMarkedCurveFamily (S : Scheme.{0}) (g n : ℕ) where
  prestable : PointedPrestableFamily S g n
  stable : HasFiniteGeometricAutomorphisms prestable

instance (S : Scheme.{0}) (g n : ℕ) : Groupoid (StableMarkedCurveFamily S g n) where
  Hom F G := MarkedFamilyIso F.prestable.projection G.prestable.projection
    F.prestable.marks G.prestable.marks
  id F := MarkedFamilyIso.refl F.prestable.projection F.prestable.marks
  comp f h := f.trans h
  inv f := f.symm
  id_comp f := MarkedFamilyIso.ext_iso (Iso.ext (by
    change 𝟙 _ ≫ f.iso.hom = f.iso.hom
    exact Category.id_comp _))
  comp_id f := MarkedFamilyIso.ext_iso (Iso.ext (by
    change f.iso.hom ≫ 𝟙 _ = f.iso.hom
    exact Category.comp_id _))
  assoc f h j := MarkedFamilyIso.ext_iso (Iso.ext (by
    change (f.iso.hom ≫ h.iso.hom) ≫ j.iso.hom = f.iso.hom ≫ h.iso.hom ≫ j.iso.hom
    exact Category.assoc _ _ _))
  inv_comp f := MarkedFamilyIso.ext_iso (Iso.ext (by
    change f.iso.inv ≫ f.iso.hom = 𝟙 _
    exact f.iso.inv_hom_id))
  comp_inv f := MarkedFamilyIso.ext_iso (Iso.ext (by
    change f.iso.hom ≫ f.iso.inv = 𝟙 _
    exact f.iso.hom_inv_id))

end WP.AlgebraicGeometry.MarkedCurves
