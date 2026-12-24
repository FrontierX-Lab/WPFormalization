import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartQuotient

/-! The original relative-one smooth charts from the partial derivatives of the actual cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra AlgebraicGeometry CategoryTheory MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] (A B : R) (j i : Fin 3) (hij : i ≠ j)

private abbrev polynomialMap : Ambient R →ₐ[R] normalizedChartRing R A B j :=
  Ideal.Quotient.mkₐ R (normalizedChartIdeal R A B j)

private theorem evaluation_eq : aeval ((polynomialMap R A B j) ∘ X) = polynomialMap R A B j := by
  apply MvPolynomial.algHom_ext
  intro k
  exact aeval_X _ _

/-- The normalized chart uses the normalized coordinate and one more for its Jacobian. -/
def normalizedChartPresentation :
    PreSubmersivePresentation R (normalizedChartRing R A B j) (Fin 3) (Fin 2) where
  toPresentation := {
    toGenerators := Generators.ofAlgHom (polynomialMap R A B j) Ideal.Quotient.mk_surjective
    relation := normalizedChartRelations R A B j
    span_range_relation_eq_ker := by
      rw [Generators.ker_eq_ker_aeval_val]
      change normalizedChartIdeal R A B j = RingHom.ker (aeval ((polynomialMap R A B j) ∘ X))
      rw [evaluation_eq]
      exact (Ideal.mk_ker (I := normalizedChartIdeal R A B j)).symm }
  map k := if k = 0 then j else i
  map_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all

/-- The determinant is the actual partial derivative in the selected second coordinate. -/
theorem normalizedChartPresentation_jacobian :
    (normalizedChartPresentation R A B j i hij).jacobian =
    polynomialMap R A B j (pderiv i (equation R A B)) := by
  let P := normalizedChartPresentation R A B j i hij
  change P.jacobian = _
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_two]
  simp only [PreSubmersivePresentation.jacobiMatrix_apply]
  have h₀₀ : pderiv (P.map 0) (P.relation 0) = 1 := by
    change pderiv j (X j - 1 : Ambient R) = 1
    simp
  have h₁₀ : pderiv (P.map 1) (P.relation 0) = 0 := by
    change pderiv i (X j - 1 : Ambient R) = 0
    simp [Ne.symm hij]
  rw [h₀₀, h₁₀, one_mul, mul_zero, sub_zero, P.algebraMap_eq]
  change aeval ((polynomialMap R A B j) ∘ X) (pderiv i (equation R A B)) = _
  rw [evaluation_eq]

/-- The actual ring of the normalized chart with its derivative determinant inverted. -/
abbrev normalizedChartSmoothRing :=
  Localization.Away (normalizedChartPresentation R A B j i hij).jacobian

/-- Inverting the selected partial derivative on an original chart gives
standard smoothness of relative dimension one over the original base. -/
theorem normalizedChartSmoothRing_standardSmooth :
    IsStandardSmoothOfRelativeDimension 1 R (normalizedChartSmoothRing R A B j i hij) := by
  let P := normalizedChartPresentation R A B j i hij
  let T := normalizedChartSmoothRing R A B j i hij
  let Q := PreSubmersivePresentation.localizationAway T P.jacobian
  let H := Q.comp P
  let C : SubmersivePresentation R T (Unit ⊕ Fin 3) (Unit ⊕ Fin 2) := {
    toPreSubmersivePresentation := H
    jacobian_isUnit := by
      change IsUnit (Q.comp P).jacobian
      rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.smul_def, PreSubmersivePresentation.localizationAway_jacobian]
      exact (IsLocalization.Away.algebraMap_isUnit (S := T) P.jacobian).mul
        (IsLocalization.Away.algebraMap_isUnit (S := T) P.jacobian) }
  apply C.isStandardSmoothOfRelativeDimension
  change (Q.comp P).dimension = 1
  rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  simp [Algebra.Presentation.dimension]

/-- The actual open embedding of the Jacobian localization into the original cubic. -/
def normalizedChartSmoothIntoCurve :
    Spec (CommRingCat.of (normalizedChartSmoothRing R A B j i hij)) ⟶
    projectiveCurve R A B :=
  Spec.map (CommRingCat.ofHom (algebraMap (normalizedChartRing R A B j)
    (normalizedChartSmoothRing R A B j i hij))) ≫
    Spec.map (CommRingCat.ofHom (normalizedChartEquiv R A B j).toRingHom) ≫ intoCurve R A B j

theorem normalizedChartSmoothIntoCurve_isOpenImmersion :
    IsOpenImmersion (normalizedChartSmoothIntoCurve R A B j i hij) := by
  let : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (normalizedChartRing R A B j)
        (normalizedChartSmoothRing R A B j i hij)))) :=
    IsOpenImmersion.of_isLocalization (normalizedChartPresentation R A B j i hij).jacobian
  let : IsIso (Spec.map (CommRingCat.ofHom (normalizedChartEquiv R A B j).toRingHom)) :=
    (Scheme.Spec.mapIso (normalizedChartEquiv R A B j).toCommRingCatIso.op).isIso_hom
  unfold normalizedChartSmoothIntoCurve intoCurve
  infer_instance

theorem normalizedChartSmoothIntoCurve_over :
    normalizedChartSmoothIntoCurve R A B j i hij ≫ toBase R A B =
    Spec.map (CommRingCat.ofHom (algebraMap R (normalizedChartSmoothRing R A B j i hij))) := by
  rw [normalizedChartSmoothIntoCurve, Category.assoc, Category.assoc, intoCurve_toBase,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change algebraMap (normalizedChartRing R A B j) (normalizedChartSmoothRing R A B j i hij)
    (normalizedChartEquiv R A B j (chartGround R A B j r)) = _
  rw [normalizedChartEquiv_ground, ← IsScalarTower.algebraMap_apply]
  rfl

theorem normalizedChartSmoothIntoCurve_relativeDimensionOne :
    SmoothOfRelativeDimension 1 (normalizedChartSmoothIntoCurve R A B j i hij ≫ toBase R A B) := by
  rw [normalizedChartSmoothIntoCurve_over]
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
      (normalizedChartSmoothRing_standardSmooth R A B j i hij))

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
