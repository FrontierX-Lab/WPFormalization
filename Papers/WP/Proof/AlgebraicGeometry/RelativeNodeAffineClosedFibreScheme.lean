import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The actual affine scheme fibre over a base quotient is its literal closed affine fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (m : Ideal R)

/-- The actual scheme pullback to the base quotient is the spectrum of the original quotient algebra. -/
def relativeNodeAffineClosedFibreIso :
    Spec (CommRingCat.of (A ⧸ m.map (algebraMap R A))) ≅
      pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)))
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A m
  let f := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  let : IsIso f := isIso_SpecMap_iff.mpr e.symm.bijective
  exact asIso f ≪≫ (pullbackSpecIso R (R ⧸ m) A).symm

/-- The actual closed fibre comparison preserves its original ground morphism. -/
theorem relativeNodeAffineClosedFibreIso_ground :
    (relativeNodeAffineClosedFibreIso (A := A) m).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ m) (A ⧸ m.map (algebraMap R A)))) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A m
  change (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ (pullbackSpecIso R (R ⧸ m) A).inv) ≫
    pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  apply congrArg Spec.map
  ext k
  exact e.symm.commutes k

/-- The actual closed fibre comparison sends every original affine function to its literal quotient. -/
theorem relativeNodeAffineClosedFibreIso_source :
    (relativeNodeAffineClosedFibreIso (A := A) m).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (m.map (algebraMap R A)))) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A m
  change (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ (pullbackSpecIso R (R ⧸ m) A).inv) ≫
    pullback.snd _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  apply e.injective
  change e (e.symm ((1 : R ⧸ m) ⊗ₜ[R] a)) = e (Ideal.Quotient.mk _ a)
  rw [e.apply_symm_apply, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]

end WP.AlgebraicGeometry
