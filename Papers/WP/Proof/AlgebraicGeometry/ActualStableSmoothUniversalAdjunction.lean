import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableOpenFunctor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSmoothUniversalEquivalence
import Mathlib.CategoryTheory.Adjunction.Basic

/-! The unchanged open represents maps from families that remain stable.
Transporting its adjunction along the smooth correspondence identifies the
right adjoint on the smooth part of the universal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev M (g : ℕ) := StableMarkedFamilyOver (Spec (CommRingCat.of ℂ)) g 1

variable {g : ℕ} (h : 2 < 2 * g)

private theorem stable_iff_finite (F : M g) :
    stableWithoutMark g F ↔ HasFiniteGeometricAutomorphisms
      (actualPointedPrestableForgetLast (n := 0) F.family.prestable) := by
  refine Iff.trans ?_ (unchanged_iff_range (𝟙 F)).symm
  constructor
  · exact fun H x _ => H x
  · exact fun H x => H ⟨x, rfl⟩

/-- The family on the maximal unchanged open, as an object of the full subcategory. -/
def restrictToUnchanged : M g ⥤ (stableWithoutMark g).FullSubcategory :=
  (stableWithoutMark g).lift (unchangedFunctor h) fun F =>
    (stable_iff_finite _).mpr (unchangedPart_stable h F)

private def includeHom (X : (stableWithoutMark g).FullSubcategory) (Y : M g)
    (a : X ⟶ (restrictToUnchanged h).obj Y) : X.obj ⟶ Y :=
  a.hom ≫ unchangedInclusion h Y

private theorem includeHom_bijective (X : (stableWithoutMark g).FullSubcategory)
    (Y : M g) : Function.Bijective (includeHom h X Y) := by
  have lift (f : X.obj ⟶ Y) := (unchangedInclusion_factor_iff h f).mpr
    ((stable_iff_finite X.obj).mp X.property)
  constructor
  · intro a b e
    apply ObjectProperty.hom_ext
    exact (lift (includeHom h X Y b)).unique e rfl
  · intro f
    obtain ⟨a, ha, _⟩ := lift f
    exact ⟨ObjectProperty.homMk a, ha⟩

/-- Maps from any unchanged family factor through the restriction by a unique
Cartesian arrow, including for changes of the test scheme. -/
def unchangedHomEquiv (X : (stableWithoutMark g).FullSubcategory) (Y : M g) :
    (X.obj ⟶ Y) ≃ (X ⟶ (restrictToUnchanged h).obj Y) :=
  (Equiv.ofBijective (includeHom h X Y) (includeHom_bijective h X Y)).symm

theorem unchangedHomEquiv_factor (X : (stableWithoutMark g).FullSubcategory) (Y : M g)
    (a : X.obj ⟶ Y) :
    ((unchangedHomEquiv h X Y) a).hom ≫ unchangedInclusion h Y = a :=
  (unchangedHomEquiv h X Y).symm_apply_apply a

/-- The actual open restriction is right adjoint to inclusion. -/
def unchangedOpenAdjunction : (stableWithoutMark g).ι ⊣ restrictToUnchanged h :=
  Adjunction.mkOfHomEquiv {
    homEquiv := unchangedHomEquiv h
    homEquiv_naturality_left_symm := fun f a =>
      Category.assoc f.hom a.hom (unchangedInclusion h _)
    homEquiv_naturality_right := by
      intro X Y Z a b
      apply (unchangedHomEquiv h X Z).symm.injective
      refine ((unchangedHomEquiv h X Z).symm_apply_apply (a ≫ b)).trans ?_
      change a ≫ b = (((unchangedHomEquiv h X Y) a).hom ≫
        (unchangedFunctor h).map b) ≫ unchangedInclusion h Z
      have hb : (unchangedFunctor h).map b ≫ unchangedInclusion h Z =
          unchangedInclusion h Y ≫ b := (unchangedCounit h).naturality b
      rw [Category.assoc, hb, ← Category.assoc, unchangedHomEquiv_factor]
  }

/-- Over the smooth universal curve, the inverse of the smooth correspondence
followed by inclusion is left adjoint to restricting a marked family to its
unchanged open and retaining its image section. -/
def smoothUniversalOpenAdjunction :
    (smoothUniversalEquivalence h).inverse ⋙ (stableWithoutMark g).ι ⊣
      restrictToUnchanged h ⋙ (smoothUniversalEquivalence h).functor :=
  (smoothUniversalEquivalence h).symm.toAdjunction.comp (unchangedOpenAdjunction h)

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
