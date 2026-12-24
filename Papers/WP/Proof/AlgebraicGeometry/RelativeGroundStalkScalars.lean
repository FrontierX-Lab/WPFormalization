import Mathlib.AlgebraicGeometry.Stalk

/-! The actual ground scalars on stalks are natural under the original morphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

universe u

namespace WP.AlgebraicGeometry

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}

/-- Ground scalars in the actual stalk, read from the spectrum of that stalk over the given ground. -/
def groundStalkScalar (q : X ⟶ Spec (CommRingCat.of K)) (x : X) :
    K →+* X.presheaf.stalk x := (Spec.preimage (X.fromSpecStalk x ≫ q)).hom

/-- A morphism over the original ground identifies the scalar homomorphisms at the original stalks. -/
theorem groundStalkScalar_natural (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of K)) (x : X) :
    (f.stalkMap x).hom.comp (groundStalkScalar q (f x)) = groundStalkScalar (f ≫ q) x := by
  have h : Spec.preimage (Y.fromSpecStalk (f x) ≫ q) ≫ f.stalkMap x =
      Spec.preimage (X.fromSpecStalk x ≫ (f ≫ q)) := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc]
  exact congrArg CommRingCat.Hom.hom h

/-- On an affine ground map, the scalar homomorphism is the original scalar inclusion followed by the usual localization map. -/
theorem groundStalkScalar_affine {A : Type u} [CommRing A] [Algebra K A]
    (p : PrimeSpectrum A) :
    groundStalkScalar (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (p : Spec (CommRingCat.of A)) =
      (StructureSheaf.toStalk A p).hom.comp (algebraMap K A) := by
  have h : Spec.preimage ((Spec (CommRingCat.of A)).fromSpecStalk p ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A))) =
      CommRingCat.ofHom (algebraMap K A) ≫ StructureSheaf.toStalk A p := by
    apply Spec.map_inj.mp
    rw [Spec.map_preimage, Spec.map_comp, Spec.fromSpecStalk_eq']
  exact congrArg CommRingCat.Hom.hom h

end WP.AlgebraicGeometry
