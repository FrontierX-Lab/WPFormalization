import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.RingTheory.TensorProduct.Maps

/-! Exact affine conductor squares descend along actual faithfully
flat algebra extension. The proof reflects the corresponding finite
limit of the original modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem isPullback_of_map {C D : Type*} [Category C] [Category D] [HasPullbacks C]
    (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] [F.ReflectsIsomorphisms]
    {W X Y Z : C} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : a ≫ f = b ≫ g) (h : IsPullback (F.map a) (F.map b) (F.map f) (F.map g)) :
    IsPullback a b f g := by
  let u := pullback.lift a b w
  let H := (IsPullback.of_hasPullback f g).map F
  let e := h.isoIsPullback _ _ H
  have hEq : F.map u = e.hom := by
    apply H.hom_ext
    · rw [← Functor.map_comp]
      exact (congrArg F.map (pullback.lift_fst a b w)).trans
        (h.isoIsPullback_hom_fst _ _ H).symm
    · rw [← Functor.map_comp]
      exact (congrArg F.map (pullback.lift_snd a b w)).trans
        (h.isoIsPullback_hom_snd _ _ H).symm
  let _ : IsIso (F.map u) := hEq ▸ inferInstanceAs (IsIso e.hom)
  let _ : IsIso u := isIso_of_reflects_iso u F
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso u) (pullback.lift_fst a b w) (pullback.lift_snd a b w)

variable (A : Type) [CommRing A]
  {W X Y Z : Type} [CommRing W] [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra A W] [Algebra A X] [Algebra A Y] [Algebra A Z]
  (a : W →ₐ[A] X) (b : W →ₐ[A] Y) (f : X →ₐ[A] Z) (g : Y →ₐ[A] Z)

private abbrev asRing {R S : Type} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (v : R →ₐ[A] S) := CommRingCat.ofHom v.toRingHom

private abbrev asModule {R S : Type} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (v : R →ₐ[A] S) := ModuleCat.ofHom (R := A) (X := R) (Y := S) v.toLinearMap

private theorem modulePullback_of_ringPullback
    (h : IsPullback (asRing A a) (asRing A b) (asRing A f) (asRing A g)) :
    IsPullback (asModule A a) (asModule A b) (asModule A f) (asModule A g) := by
  apply isPullback_of_map (forget (ModuleCat A))
  · ext x
    exact ConcreteCategory.congr_hom h.w x
  · exact h.map (forget CommRingCat)

private theorem ringPullback_of_modulePullback
    (h : IsPullback (asModule A a) (asModule A b) (asModule A f) (asModule A g)) :
    IsPullback (asRing A a) (asRing A b) (asRing A f) (asRing A g) := by
  apply isPullback_of_map (forget CommRingCat)
  · ext x
    exact ConcreteCategory.congr_hom h.w x
  · exact h.map (forget (ModuleCat A))

variable (T : Type) [CommRing T] [Algebra A T] [Module.FaithfullyFlat A T]

private abbrev baseChange {R S : Type} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (v : R →ₐ[A] S) : T ⊗[A] R →ₐ[A] T ⊗[A] S :=
  Algebra.TensorProduct.map (AlgHom.id A T) v

private abbrev tensorFunctor := tensorLeft (ModuleCat.of A T)

private instance tensorFunctor_reflectsIsomorphisms : (tensorFunctor A T).ReflectsIsomorphisms := by
  constructor
  intro M N v hv
  rw [ConcreteCategory.isIso_iff_bijective] at hv ⊢
  change Function.Bijective (v.hom.lTensor T) at hv
  rwa [Module.FaithfullyFlat.lTensor_bijective_iff_bijective] at hv

omit [Module.FaithfullyFlat A T] in
private theorem tensor_map {R S : Type} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (v : R →ₐ[A] S) :
    (tensorFunctor A T).map (asModule A v) = asModule A (baseChange A T v) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext t r
  rfl

set_option maxHeartbeats 1000000 in
-- The exact four original scalar-extended morphisms are compared before reflecting the limit.
/-- An exact affine ring conductor square of actual algebras is a
pullback if its literal scalar extension along an actual faithfully
flat algebra is a pullback. -/
theorem actualAffineConductorRingPullback_of_faithfullyFlat
    (w : f.comp a = g.comp b)
    (h : IsPullback (asRing A (baseChange A T a)) (asRing A (baseChange A T b))
      (asRing A (baseChange A T f)) (asRing A (baseChange A T g))) :
    IsPullback (asRing A a) (asRing A b) (asRing A f) (asRing A g) := by
  apply ringPullback_of_modulePullback
  apply isPullback_of_map (tensorFunctor A T)
  · ext x
    exact DFunLike.congr_fun w x
  · simpa only [tensor_map] using modulePullback_of_ringPullback A _ _ _ _ h

end WP.AlgebraicGeometry.MarkedCurves
