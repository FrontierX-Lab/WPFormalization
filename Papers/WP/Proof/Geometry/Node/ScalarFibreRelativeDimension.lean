import Papers.WP.Proof.Geometry.Node.ScalarFibreConnected
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The true nonzero scalar fibre is smooth of relative dimension one over K.
This uses its actual two polynomial charts, not a Krull-dimension label. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ScalarFibreGeometry
open Polynomial AlgebraicGeometry CategoryTheory
open scoped WP.Geometry.NonzeroProjectiveLine

/-- The actual coefficient map on one-variable polynomial schemes has
standard smooth relative dimension one. -/
theorem polynomialGround_relativeDimension_one (R : Type*) [CommRing R] :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R (MvPolynomial (Fin 1) R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial_fin
  have hs : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv R (Fin 1))
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr hs

variable (K : Type*) [Field K] (c : K) (hc : c ≠ 0)

include hc in
theorem nonzero_relativeDimension_one :
    SmoothOfRelativeDimension 1 (ProjectiveScalarFibre.structureMorphism K c) := by
  let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 1)
    (f := ProjectiveScalarFibre.structureMorphism K c)
      (𝒰 := NonzeroProjectiveLine.twoChartCover K c hc)).mpr
  intro b
  change Bool at b
  change SmoothOfRelativeDimension 1 (NonzeroProjectiveLine.polynomialChart K c b ≫
    ProjectiveScalarFibre.structureMorphism K c)
  rw [NonzeroProjectiveLine.polynomialChart_ground]
  exact polynomialGround_relativeDimension_one K

theorem complexNonzero_relativeDimension_one (c : ℂ) (hc : c ≠ 0) :
    SmoothOfRelativeDimension 1 (ProjectiveScalarFibre.structureMorphism ℂ c) :=
  nonzero_relativeDimension_one ℂ c hc

end WP.Geometry.ScalarFibreGeometry
