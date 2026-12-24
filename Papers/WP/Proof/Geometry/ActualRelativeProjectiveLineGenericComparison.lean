import Papers.WP.Proof.Geometry.ActualLocalizedMarkedCoordinateFactors
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-! Extensionality on the actual relative line from its generic Laurent
chart, using each of its two original affine polynomial charts. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Polynomial

namespace WP.Geometry.RelativeP1

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

private abbrev GenericRing := FractionRing (LaurentPolynomial R)

/-- The same base coefficients in the fraction ring of the actual Laurent chart. -/
def genericRelativeBaseMap : R →+* GenericRing R :=
  (algebraMap (LaurentPolynomial R) (GenericRing R)).comp LaurentPolynomial.C

/-- The finite coordinate in the fraction ring of the actual Laurent chart. -/
def genericRelativeFiniteCoordinate : GenericRing R :=
  algebraMap (LaurentPolynomial R) (GenericRing R) (LaurentPolynomial.T (-1))

theorem genericRelativeFiniteCoordinate_isUnit : IsUnit (genericRelativeFiniteCoordinate R) :=
  (LaurentPolynomial.isUnit_T (-1)).map (algebraMap (LaurentPolynomial R) (GenericRing R))

theorem genericRelativeFiniteCoordinate_sub_one_ne_zero [Nontrivial R] :
    genericRelativeFiniteCoordinate R - 1 ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  rw [genericRelativeFiniteCoordinate,
    ← map_one (algebraMap (LaurentPolynomial R) (GenericRing R))] at he
  have hLaurent := (IsFractionRing.injective (LaurentPolynomial R) (GenericRing R)) he
  have hT : LaurentPolynomial.T (R := R) 1 = 1 := by
    simpa only [LaurentPolynomial.invert_T, neg_neg, map_one] using
      congrArg (LaurentPolynomial.invert (R := R)) hLaurent
  have hX : (X : Polynomial R) = 1 := by
    apply Polynomial.toLaurent_injective
    rw [Polynomial.toLaurent_X, map_one]
    exact hT
  have hCoeff := congrArg (fun p : Polynomial R => p.coeff 1) hX
  have h₁ : (1 : R) = 0 := by
    simpa only [Polynomial.coeff_X_one, Polynomial.coeff_one, Nat.one_ne_zero, ite_false]
      using hCoeff
  exact one_ne_zero h₁

private def genericPolynomialRingMap (b : Bool) : Polynomial R →+* GenericRing R :=
  (algebraMap (LaurentPolynomial R) (GenericRing R)).comp (overlapRingMap R b)

private theorem genericPolynomialRingMap_injective (b : Bool) :
    Function.Injective (genericPolynomialRingMap R b) := by
  apply (IsFractionRing.injective (LaurentPolynomial R) (GenericRing R)).comp
  cases b
  · rw [negative_overlap, positive_overlap]
    exact LaurentPolynomial.invert.injective.comp Polynomial.toLaurent_injective
  · rw [positive_overlap]
    exact Polynomial.toLaurent_injective

/-- The generic point uses the original affine overlap and the actual
fraction ring of its coordinate ring. -/
def genericRelativeLineProbe : Spec (CommRingCat.of (GenericRing R)) ⟶ Line K R ρ :=
  Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial R) (GenericRing R))) ≫
    overlapMorphism R false ≫ polynomialChart K R ρ false

@[reassoc] theorem genericRelativeLineProbe_chart (b : Bool) :
    Spec.map (CommRingCat.ofHom (genericPolynomialRingMap R b)) ≫ polynomialChart K R ρ b =
      genericRelativeLineProbe K R ρ := by
  rw [genericRelativeLineProbe, genericPolynomialRingMap, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]
  cases b
  · rfl
  · rw [overlap_square]
    rfl

/-- The actual generic map reads the finite polynomial coordinate. -/
theorem genericRelativeLineProbe_as_finite :
    genericRelativeLineProbe K R ρ =
      MarkedCoordinateFactors.probe K R ρ (genericRelativeBaseMap R) false
        (genericRelativeFiniteCoordinate R) := by
  rw [← genericRelativeLineProbe_chart K R ρ false, MarkedCoordinateFactors.probe]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    change algebraMap (LaurentPolynomial R) (GenericRing R) (overlapRingMap R false (C c)) =
      Polynomial.eval₂ (genericRelativeBaseMap R) (genericRelativeFiniteCoordinate R) (C c)
    rw [overlapRingMap_C, Polynomial.eval₂_C]
    rfl
  · change algebraMap (LaurentPolynomial R) (GenericRing R) (overlapRingMap R false X) =
      Polynomial.eval₂ (genericRelativeBaseMap R) (genericRelativeFiniteCoordinate R) X
    rw [overlapRingMap_X, Polynomial.eval₂_X]
    rfl

/-- Whole morphisms from the actual relative line to a separated scheme
are determined by their values on the original generic Laurent chart. -/
theorem relativeLine_hom_ext_of_generic [IsDomain R] {Y : Scheme} [Y.IsSeparated]
    {f g : Line K R ρ ⟶ Y}
    (h : genericRelativeLineProbe K R ρ ≫ f = genericRelativeLineProbe K R ρ ≫ g) :
    f = g := by
  refine (twoChartCover K R ρ).hom_ext _ _ fun b => ?_
  change polynomialChart K R ρ b ≫ f = polynomialChart K R ρ b ≫ g
  let s := Spec.map (CommRingCat.ofHom (genericPolynomialRingMap R b))
  have hS : IsDominant s := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (genericPolynomialRingMap R b))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (genericPolynomialRingMap_injective R b)]
    exact bot_le
  let := hS
  apply ext_of_isDominant s
  change Spec.map (CommRingCat.ofHom (genericPolynomialRingMap R b)) ≫
      polynomialChart K R ρ b ≫ f = _
  rwa [genericRelativeLineProbe_chart_assoc, genericRelativeLineProbe_chart_assoc]

end WP.Geometry.RelativeP1
