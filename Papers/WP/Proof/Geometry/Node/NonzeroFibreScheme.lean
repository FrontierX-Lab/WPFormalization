import Papers.WP.Proof.Geometry.Node.NonzeroFibreLaurent
import Papers.WP.Proof.Geometry.Node.NodeSmoothingScheme
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Actual categorical fibres of the unchanged XY morphism at c ≠ 0 are
Laurent spectra; both projections and the smooth structure map are proved.
No global DM, properness or projective-family identification is asserted.
-/
noncomputable section
namespace WP.Geometry.NodeFibreAt
open Polynomial NodeSmoothing AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial.Bivariate TensorProduct WP.Geometry.NodeBaseChange

variable (K : Type*) [Field K]

def scalarMorphism (c : K) : Spec (CommRingCat.of K) ⟶ parameterScheme K :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval c : K[X] →ₐ[K] K).toRingHom)

abbrev SchemeFibreAt (c : K) := pullback (smoothingMorphism K) (scalarMorphism K c)

def nonzeroFibreSpecIso (c : K) (hc : c ≠ 0) :
    SchemeFibreAt K c ≅ Spec (CommRingCat.of (LaurentPolynomial K)) := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  exact AlgebraicGeometry.pullbackSpecIso K[X] K[X][Y] K ≪≫
    Scheme.Spec.mapIso (tensorLaurentEquiv K c hc).symm.toRingEquiv.toCommRingCatIso.op

theorem nonzeroFibreSpecIso_inv_fst (c : K) (hc : c ≠ 0) :
    (nonzeroFibreSpecIso K c hc).inv ≫ pullback.fst (smoothingMorphism K) (scalarMorphism K c) =
      Spec.map (CommRingCat.ofHom (planeLaurentHom K c hc).toRingHom) := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  change (Spec.map (CommRingCat.ofHom (tensorLaurentEquiv K c hc).toRingHom) ≫
    (AlgebraicGeometry.pullbackSpecIso K[X] K[X][Y] K).inv) ≫ _ = _
  dsimp only [smoothingMorphism, scalarMorphism, totalScheme, parameterScheme]
  rw [Category.assoc, AlgebraicGeometry.pullbackSpecIso_inv_fst]
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (tensorLaurentEquiv_comp_left K c hc)

theorem nonzeroFibreSpecIso_inv_snd (c : K) (hc : c ≠ 0) :
    (nonzeroFibreSpecIso K c hc).inv ≫ pullback.snd (smoothingMorphism K) (scalarMorphism K c) =
      Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))) := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  change (Spec.map (CommRingCat.ofHom (tensorLaurentEquiv K c hc).toRingHom) ≫
    (AlgebraicGeometry.pullbackSpecIso K[X] K[X][Y] K).inv) ≫ _ = _
  dsimp only [smoothingMorphism, scalarMorphism, totalScheme, parameterScheme]
  rw [Category.assoc, AlgebraicGeometry.pullbackSpecIso_inv_snd, ← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (tensorLaurentEquiv_comp_right K c hc)

theorem laurentAlgebra_smooth : Algebra.Smooth K (LaurentPolynomial K) := by
  let : IsScalarTower K K[X] (LaurentPolynomial K) := Hyperbola.laurentScalarTower K
  have : Algebra.Smooth K K[X] := {}
  have : Algebra.Smooth K[X] (LaurentPolynomial K) :=
    Algebra.Smooth.of_isLocalization_Away (X : K[X])
  exact Algebra.Smooth.comp K K[X] (LaurentPolynomial K)

theorem laurentSpec_smooth : AlgebraicGeometry.Smooth
    (Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K)))) :=
  (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (laurentAlgebra_smooth K))

/-- The actual categorical nonzero fibre is smooth over the given field. -/
theorem nonzeroFibre_smooth (c : K) (hc : c ≠ 0) :
    AlgebraicGeometry.Smooth (pullback.snd (smoothingMorphism K) (scalarMorphism K c)) := by
  have hs : AlgebraicGeometry.Smooth
      ((nonzeroFibreSpecIso K c hc).inv ≫
        pullback.snd (smoothingMorphism K) (scalarMorphism K c)) := by
    rw [nonzeroFibreSpecIso_inv_snd]
    exact laurentSpec_smooth K
  have ht := HasRingHomProperty.comp_of_isOpenImmersion
    (P := @AlgebraicGeometry.Smooth) (nonzeroFibreSpecIso K c hc).hom _ hs
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using ht

def complexNonzeroFibreSpecIso (c : ℂ) (hc : c ≠ 0) :
    SchemeFibreAt ℂ c ≅ Spec (CommRingCat.of (LaurentPolynomial ℂ)) :=
  nonzeroFibreSpecIso ℂ c hc

theorem complexNonzeroFibre_smooth (c : ℂ) (hc : c ≠ 0) :
    AlgebraicGeometry.Smooth (pullback.snd (smoothingMorphism ℂ) (scalarMorphism ℂ c)) :=
  nonzeroFibre_smooth ℂ c hc

end WP.Geometry.NodeFibreAt
