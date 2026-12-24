import Papers.WP.Proof.AlgebraicGeometry.FaithfullyFlatAffineLineProperties
import Mathlib.Algebra.Category.ModuleCat.Descent

/-! Actual rank-one affine module descent along the given faithfully flat
ring map, with the recovery isomorphism retaining its supplied coaction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S]

private abbrev coefficientExtension :=
  ModuleCat.extendScalars (algebraMap R S)

local instance : ComonadicLeftAdjoint (coefficientExtension R S) :=
  comonadicExtendScalars (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

/-- An affine descent datum for the original extension of scalars as an
actual module coalgebra. -/
abbrev AffineModuleCoactionDatum :=
  (comonadicAdjunction (coefficientExtension R S)).toComonad.Coalgebra

variable {R S} (D : AffineModuleCoactionDatum R S)

private abbrev coefficientComparison :=
  Comonad.comparison (comonadicAdjunction (coefficientExtension R S))

/-- The original affine coefficient module recovered by the comparison
equivalence from the supplied coaction. -/
def recoveredAffineModule : ModuleCat R :=
  (coefficientComparison (R := R) (S := S)).asEquivalence.inverse.obj D

/-- Recovery holds in the category of actual coalgebras, preserving the
supplied coaction on the same cover module. -/
def recoveredAffineModule_coactionIso :
    (coefficientComparison (R := R) (S := S)).obj (recoveredAffineModule D) ≅ D :=
  (coefficientComparison (R := R) (S := S)).asEquivalence.counitIso.app D

/-- A comparison of actual cover coactions induces a comparison of the
recovered modules over their common original affine base. -/
def recoveredAffineModule_mapIso {E : AffineModuleCoactionDatum R S} (e : D ≅ E) :
    recoveredAffineModule D ≅ recoveredAffineModule E :=
  (coefficientComparison (R := R) (S := S)).asEquivalence.inverse.mapIso e

/-- The chosen recoveries preserve the supplied comparison on the actual
cover coalgebras. -/
theorem recoveredAffineModule_coactionIso_naturality {E : AffineModuleCoactionDatum R S}
    (e : D ≅ E) :
    (coefficientComparison (R := R) (S := S)).map (recoveredAffineModule_mapIso D e).hom ≫
        (recoveredAffineModule_coactionIso E).hom =
      (recoveredAffineModule_coactionIso D).hom ≫ e.hom :=
  (coefficientComparison (R := R) (S := S)).asEquivalence.counitIso.hom.naturality e.hom

omit [Module.FaithfullyFlat R S] in
/-- The coefficient module of actual extension of scalars is the tensor module
with the supplied algebra action. -/
theorem affineCoefficientExtension_obj (M : ModuleCat R) :
    (ModuleCat.extendScalars (algebraMap R S)).obj M = ModuleCat.of S (S ⊗[R] M) := by
  change (letI : Algebra R S := (algebraMap R S).toAlgebra
    ModuleCat.of S (S ⊗[R] M)) = _
  rw [toAlgebra_algebraMap]

/-- The actual scalar-extension linear equivalence recovers the original
cover module. -/
def recoveredAffineModule_linearEquiv :
    (S ⊗[R] recoveredAffineModule D) ≃ₗ[S] D.A :=
  (eqToIso (affineCoefficientExtension_obj (S := S) (recoveredAffineModule D)).symm ≪≫
    (comonadicAdjunction (coefficientExtension R S)).toComonad.forget.mapIso
      (recoveredAffineModule_coactionIso D)).toLinearEquiv

/-- A finite flat rank-one cover module descends to a finitely presented
projective module with rank one at every point of the original base. -/
theorem recoveredAffineModule_lineProperties [Module.FinitePresentation S D.A] [Module.Flat S D.A]
    (h : ∀ q : PrimeSpectrum S, Module.rankAtStalk (R := S) D.A q = 1) :
    Module.FinitePresentation R (recoveredAffineModule D) ∧
      Module.Projective R (recoveredAffineModule D) ∧
      (∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (recoveredAffineModule D) p = 1) := by
  let e := recoveredAffineModule_linearEquiv D
  let : Module.FinitePresentation S (S ⊗[R] recoveredAffineModule D) :=
    e.finitePresentation_iff.mpr inferInstance
  let : Module.Flat S (S ⊗[R] recoveredAffineModule D) :=
    Module.Flat.of_linearEquiv e
  refine affineModule_lineProperties_of_faithfullyFlat (S := S) (R := R) fun q => ?_
  exact congrFun (Module.rankAtStalk_eq_of_equiv e) q |>.trans (h q)

end WP.AlgebraicGeometry
