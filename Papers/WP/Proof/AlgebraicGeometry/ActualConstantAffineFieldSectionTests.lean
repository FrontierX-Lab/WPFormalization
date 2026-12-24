import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSchemeSectionTests
import Papers.WP.Proof.AlgebraicGeometry.ActualFieldTestLocalizationDetection
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Field sections of an actual constant affine family jointly detect its sections. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D A : Type} [Field K] [CommRing D] [Algebra K D]
  [CommRing A] [Algebra K A]

private abbrev S (B : Type) [CommRing B] := Spec (CommRingCat.of B)

/-- The original field point on the constant affine chart. -/
abbrev actualConstantAffineFieldTest (p : D →ₐ[K] K) :
    S A ⟶ S (D ⊗[K] A) :=
  Spec.map (CommRingCat.ofHom (actualFieldTestTensorMap p).toRingHom)

/-- These are the actual Cartesian field-point arrows; the first projection
is the chosen parameter point and the second projection is unchanged. -/
theorem actualConstantAffineFieldTest_pullback (p : D →ₐ[K] K) :
    actualConstantAffineFieldTest (A := A) p ≫ (pullbackSpecIso K D A).inv =
      pullback.lift
        (Spec.algebraMap K A ≫ Spec.map (CommRingCat.ofHom p.toRingHom)) (𝟙 (S A))
        (by
          rw [Category.assoc, ← Spec.map_comp, Category.id_comp]
          have h : CommRingCat.ofHom (algebraMap K D) ≫ CommRingCat.ofHom p.toRingHom =
              𝟙 (CommRingCat.of K) := by
            ext k
            exact p.commutes k
          rw [h, Spec.map_id, Category.comp_id]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSpecIso_inv_fst, pullback.lift_fst, ← Spec.map_comp,
      ← Spec.map_comp]
    apply congrArg Spec.map
    ext d
    exact Algebra.TensorProduct.productMap_left_apply _ _ d
  · rw [Category.assoc, pullbackSpecIso_inv_snd, pullback.lift_snd, ← Spec.map_comp]
    rw [← Spec.map_id]
    apply congrArg Spec.map
    ext a
    exact Algebra.TensorProduct.productMap_right_apply _ _ a

/-- Joint detection of the true parameter ring on the original field values
detects sections on every open of the Cartesian constant affine chart. -/
theorem actualConstantAffineFieldTest_sections [IsDomain A]
    {ι : Type} (p : ι → D →ₐ[K] K)
    (h : ∀ w, (∀ i, p i w = 0) → w = 0) :
    ActualSchemeSectionTests (fun i => actualConstantAffineFieldTest (A := A) (p i)) := by
  apply actualAffineSchemeSectionTests_of_appTop
  intro w hw
  let e := Scheme.ΓSpecIso (CommRingCat.of (D ⊗[K] A))
  apply e.commRingCatIsoToRingEquiv.injective
  rw [map_zero]
  apply actualFieldTestTensorMap_zero p h
  intro i
  let f := CommRingCat.ofHom (actualFieldTestTensorMap (A := A) (p i)).toRingHom
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) w
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      ((actualConstantAffineFieldTest (p i)).appTop w) =
    actualFieldTestTensorMap (p i) (e.hom w) at hn
  rw [hw i, map_zero] at hn
  exact hn.symm

end WP.AlgebraicGeometry.MarkedCurves
