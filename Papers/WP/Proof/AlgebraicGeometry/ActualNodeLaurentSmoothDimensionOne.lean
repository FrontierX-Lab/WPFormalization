import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpandedScheme
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The literal Laurent overlap of an expanded node is smooth of relative dimension one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u w : B)

/-- The literal overlapping Laurent chart of the expanded node is smooth of
relative dimension one over its actual coefficient scheme. -/
theorem expandedMarkChart_smoothOfRelativeDimensionOne :
    SmoothOfRelativeDimension 1 (expandedMarkChart u w ≫ expandedProjection u w) := by
  let : IsScalarTower B (Polynomial B) (LaurentPolynomial B) :=
    IsScalarTower.of_algebraMap_eq fun x => (Polynomial.toLaurent_C x).symm
  let j := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial B) (LaurentPolynomial B)))
  let p := Spec.map (CommRingCat.ofHom (algebraMap B (Polynomial B)))
  let : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial B)
  let : SmoothOfRelativeDimension 0 j := (Etale.iff_smoothOfRelativeDimension_zero j).mp inferInstance
  have hPoly : Algebra.IsStandardSmoothOfRelativeDimension 1 B (Polynomial B) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv (R := B) (Fin 1))
  let : SmoothOfRelativeDimension 1 p := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    (RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)) _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr hPoly))
  have hp : j ≫ p = expandedMarkChart u w ≫ expandedProjection u w := by
    rw [expandedMarkChart_toCoefficientBase u w, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq B (Polynomial B) (LaurentPolynomial B)).symm)
  rw [← hp]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ p))

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
