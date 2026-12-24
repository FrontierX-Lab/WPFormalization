import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Affine scalar naturality of the actual scheme/coordinate algebra point equivalence. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

universe u

namespace WP.AlgebraicGeometry

variable {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- A genuine morphism of affine scalar algebras gives a map over the original affine base. -/
theorem actualSpecMap_algHom_over (g : B →ₐ[R] C) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.algebraMap R B =
      Spec.algebraMap R C := by
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R C))
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext g.comp_algebraMap)

/-- Precomposition by the actual scalar morphism is composition of the actual coordinate
algebra points. -/
theorem actualSpecHomEquivAlgHom_precompose (g : B →ₐ[R] C)
    (f : {f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) //
      f ≫ Spec.algebraMap R A = Spec.algebraMap R B}) :
    Spec.homEquivAlgHom
      (⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ f.val, by
        rw [Category.assoc, f.property, actualSpecMap_algHom_over g]⟩ :
        {f : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of A) //
          f ≫ Spec.algebraMap R A = Spec.algebraMap R C}) =
      g.comp (Spec.homEquivAlgHom f) := by
  ext x
  change (Spec.preimage (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ f.val)).hom x =
    g.toRingHom ((Spec.preimage f.val).hom x)
  simp only [Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, RingHom.comp_apply]

end WP.AlgebraicGeometry
