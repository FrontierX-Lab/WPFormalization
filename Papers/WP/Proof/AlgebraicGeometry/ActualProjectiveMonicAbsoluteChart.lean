import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionMonicOpenCover
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAbsoluteAdjunctionDual

/-! The monic presentations of a genuine finite projection carry their
actual absolute native adjunction and finite-dual evaluation on the
original affine source section rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.HypersurfaceExt WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation

variable {K : Type} [Field K] {X : Scheme.{0}} {E : X ⟶ projectiveLine K}
  (C : ActualProjectiveLineMonicPresentation E)

private abbrev U := (linePolynomialChart K C.chart).opensRange
private abbrev R := Localization.Away C.coefficient
private abbrev B := Γ(X, E ⁻¹ᵁ C.openSet)

private abbrev chartEquiv :=
  (affineImageSectionsIso (linePolynomialChart K C.chart)).commRingCatIsoToRingEquiv

/-- The literal coefficient of the original polynomial chart cutting out
this actual principal open. -/
def polynomialCoefficient : K[X] := chartEquiv C C.coefficient

private abbrev S := Localization.Away C.polynomialCoefficient

/-- The original coefficient localization is the localization at the
same polynomial on the actual affine line. -/
def polynomialCoefficientEquiv : R C ≃+* S C :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers C.coefficient)
    (T := Submonoid.powers C.polynomialCoefficient) _ _ (chartEquiv C)
    (Submonoid.map_powers _ C.coefficient)

/-- The actual monic equation in the original localized polynomial coordinates. -/
def absolutePolynomial : (S C)[X] := C.polynomial.map (C.polynomialCoefficientEquiv.toRingHom)

/-- The actual coefficient change preserves the monic equation. -/
theorem absolutePolynomial_monic : C.absolutePolynomial.Monic :=
  C.monic.map C.polynomialCoefficientEquiv.toRingHom

/-- The genuine localized polynomial action on the original source sections. -/
@[instance_reducible]
def absoluteAlgebra : Algebra (S C) (B C) := by
  let : Algebra (R C) (B C) := actualFinitePrincipalOpenAlgebra E (U C)
    (isAffineOpen_opensRange (linePolynomialChart K C.chart)) C.coefficient
  exact ((algebraMap (R C) (B C)).comp C.polynomialCoefficientEquiv.symm.toRingHom).toAlgebra

set_option maxHeartbeats 1700000 in
-- Transport the original scalar action on the literal principal open through its chart equivalence.
/-- The original source ring is the genuine monic hypersurface algebra
in the absolute localized polynomial coordinates. -/
def absoluteComparison :
    letI := C.absoluteAlgebra
    AdjoinRoot C.absolutePolynomial ≃ₐ[S C] B C := by
  let : Algebra (R C) (B C) := actualFinitePrincipalOpenAlgebra E (U C)
    (isAffineOpen_opensRange (linePolynomialChart K C.chart)) C.coefficient
  let : Algebra (S C) (B C) := C.absoluteAlgebra
  let c := C.polynomialCoefficientEquiv
  let p := C.absolutePolynomial
  let t := AdjoinRoot.mapRingEquiv c C.polynomial p (Associated.refl _)
  let e : AdjoinRoot C.polynomial ≃ₐ[R C] B C := C.comparison
  refine AlgEquiv.ofRingEquiv (R := S C) (A₁ := AdjoinRoot p) (A₂ := B C)
    (f := t.symm.trans e.toRingEquiv) ?_
  intro a
  have ht : t.symm (algebraMap (S C) (AdjoinRoot p) a) =
      algebraMap (R C) (AdjoinRoot C.polynomial) (c.symm a) := by
    apply t.injective
    rw [RingEquiv.apply_symm_apply]
    change AdjoinRoot.of p a = t (AdjoinRoot.of C.polynomial (c.symm a))
    change AdjoinRoot.of p a =
      AdjoinRoot.mapRingEquiv c C.polynomial p (Associated.refl _)
        (AdjoinRoot.of C.polynomial (c.symm a))
    rw [AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
    exact congrArg (AdjoinRoot.of p) (c.apply_symm_apply a).symm
  change e (t.symm (algebraMap (S C) (AdjoinRoot p) a)) = algebraMap (R C) (B C) (c.symm a)
  rw [ht, e.commutes]

/-- A point of the actual principal open detects the nontriviality
of its genuine localized coefficient algebra. -/
theorem absoluteCoefficient_nontrivial (y : projectiveLine K) (hy : y ∈ C.openSet) :
    Nontrivial (S C) := by
  let b := actualAffineBasicOpenCoefficientEquiv (U C)
    (isAffineOpen_opensRange (linePolynomialChart K C.chart)) C.coefficient
  let e := (C.polynomialCoefficientEquiv.symm.trans b.toRingEquiv).toRingHom
  exact (((projectiveLine K).presheaf.germ C.openSet y hy).hom.comp e).domain_nontrivial

/-- The native absolute adjunction of the actual original monic
projection chart identifies with its genuine source finite dual. -/
def absoluteAdjunctionDual [Nontrivial (S C)] :
    letI := C.absoluteAlgebra
    letI := actualMonogenicAbsoluteAdjunctionGround C.polynomialCoefficient C.absolutePolynomial
    actualMonogenicAbsoluteAdjunction C.polynomialCoefficient C.absolutePolynomial ≃ₗ[S C]
      Module.Dual (S C) (B C) :=
  @actualMonogenicAbsoluteAdjunctionDual K _ C.polynomialCoefficient _ C.absolutePolynomial
    C.absolutePolynomial_monic (B C) _ C.absoluteAlgebra C.absoluteComparison

set_option maxRecDepth 4000 in
/-- The literal original ambient top differential gives the actual
finite-dual frame, with the specified source multiplication. -/
theorem absoluteAdjunctionDual_connecting [Nontrivial (S C)] (a : (S C)[X]) (b : B C) :
    letI := C.absoluteAlgebra
    letI := actualMonogenicAbsoluteAdjunctionGround C.polynomialCoefficient C.absolutePolynomial
    letI := actualFiniteAlgebraDualModule (R := S C) (B := B C)
    C.absoluteAdjunctionDual
      (connecting (Polynomial (S C)) C.absolutePolynomial
        (actualMonogenicAmbientTop C.polynomialCoefficient) C.absolutePolynomial_monic.isRegular
        (a • actualMonogenicAmbientVolume C.polynomialCoefficient)) b =
      actualMonogenicChartDualFrame C.absolutePolynomial_monic C.absoluteComparison
        (C.absoluteComparison (AdjoinRoot.mk C.absolutePolynomial a)) b :=
  @actualMonogenicAbsoluteAdjunctionDual_connecting K _ C.polynomialCoefficient _
    C.absolutePolynomial C.absolutePolynomial_monic (B C) _ C.absoluteAlgebra
    C.absoluteComparison a b

end WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation
