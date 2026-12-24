import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAbsoluteAmbientCotangent
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicChartDualModule
import Papers.WP.Proof.Geometry.Node.OriginalConicAdjunctionCharts

/-! The original absolute monic hypersurface adjunction line identifies
with the finite dual through the genuine ordered ambient two-forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial KaehlerDifferential
open WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt

namespace WP.AlgebraicGeometry

variable {K : Type} [CommRing K]

private abbrev A (r : K[X]) := Localization.Away r
private abbrev P (r : K[X]) := Polynomial (A r)

/-- Genuine absolute top differentials of the actual monic ambient. -/
abbrev actualMonogenicAmbientTop (r : K[X]) := ⋀[P r]^2 Ω[P r⁄K]

/-- The original ordered ambient differential frames the actual exterior line. -/
def actualMonogenicAmbientTopEquiv (r : K[X]) : actualMonogenicAmbientTop r ≃ₗ[P r] P r :=
  ((actualMonogenicAmbientCotangentBasis r).exteriorPower 2).repr.trans
    (Finsupp.uniqueLinearEquiv (P r) (P r) fullPair)

/-- The actual original ordered wedge of outer and line differentials. -/
def actualMonogenicAmbientVolume (r : K[X]) : actualMonogenicAmbientTop r :=
  (actualMonogenicAmbientTopEquiv r).symm 1

/-- The actual generator is the wedge of both original derivatives, in
outer-coordinate, line-coordinate order. -/
theorem actualMonogenicAmbientVolume_eq_wedge (r : K[X]) :
    actualMonogenicAmbientVolume r = exteriorPower.ιMulti (P r) 2
      (fun i : Fin 2 => D K (P r) (actualMonogenicAmbientCoordinateMap r (MvPolynomial.X i))) := by
  have h : ((actualMonogenicAmbientCotangentBasis r).exteriorPower 2) fullPair =
      exteriorPower.ιMulti (P r) 2
        (fun i : Fin 2 => D K (P r)
          (actualMonogenicAmbientCoordinateMap r (MvPolynomial.X i))) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, fullPair_embedding]
    congr 1
    ext i
    exact actualMonogenicAmbientCotangentBasis_coordinate r i
  apply (actualMonogenicAmbientTopEquiv r).injective
  rw [← h, actualMonogenicAmbientVolume, LinearEquiv.apply_symm_apply]
  simp [actualMonogenicAmbientTopEquiv]

/-- Actual native divisor adjunction with absolute ambient top forms. -/
abbrev actualMonogenicAbsoluteAdjunction (r : K[X]) (f : P r) :=
  nativeExtOne (P r) f (actualMonogenicAmbientTop r)

/-- Ground coefficient action on the original absolute adjunction group. -/
@[instance_reducible]
def actualMonogenicAbsoluteAdjunctionGround (r : K[X]) (f : P r) :
    Module (A r) (actualMonogenicAbsoluteAdjunction r f) :=
  Module.compHom _ (Polynomial.C : A r →+* P r)

variable {r : K[X]} [Nontrivial (A r)] {p : P r} (hp : p.Monic)

private abbrev absoluteComparison :=
  nativeCoefficientEquiv (P r) p (actualMonogenicAmbientTop r) (P r) hp.isRegular
    (actualMonogenicAmbientTopEquiv r)

private abbrev relativeComparison :=
  nativeCoefficientEquiv (P r) p Ω[P r⁄A r] (P r) hp.isRegular
    (KaehlerDifferential.polynomialEquiv (A r))

/-- Stripping off the original line differential identifies the actual
absolute monic adjunction with its original relative adjunction. -/
def actualMonogenicAbsoluteRelativeAdjunction :
    actualMonogenicAbsoluteAdjunction r p ≃ₗ[P r] actualMonogenicRelativeAdjunction p :=
  (absoluteComparison hp).trans (relativeComparison hp).symm

omit [Nontrivial (A r)] in
/-- The original absolute connecting class goes to the monic relative
class of the original outer differential. -/
theorem actualMonogenicAbsoluteRelativeAdjunction_connecting (a : P r) :
    actualMonogenicAbsoluteRelativeAdjunction hp
      (connecting (P r) p (actualMonogenicAmbientTop r) hp.isRegular
        (a • actualMonogenicAmbientVolume r)) =
      connecting (P r) p Ω[P r⁄A r] hp.isRegular (a • D (A r) (P r) X) := by
  apply (relativeComparison hp).injective
  change relativeComparison hp ((relativeComparison hp).symm (absoluteComparison hp _)) =
    relativeComparison hp _
  have hD : KaehlerDifferential.polynomialEquiv (A r) (D (A r) (P r) X) = 1 := by
    rw [← (KaehlerDifferential.polynomialEquiv (A r)).apply_symm_apply 1,
      KaehlerDifferential.polynomialEquiv_symm, one_smul]
  simp only [LinearEquiv.apply_symm_apply, nativeCoefficientEquiv_connecting,
    LinearEquiv.map_smul, hD, actualMonogenicAmbientVolume]

variable {B : Type} [CommRing B] [Algebra (A r) B] (e : AdjoinRoot p ≃ₐ[A r] B)

/-- In the genuine absolute monic adjunction presentation, the actual
chart ring has the original source finite dual. -/
def actualMonogenicAbsoluteAdjunctionDual :
    letI := actualMonogenicAbsoluteAdjunctionGround r p
    actualMonogenicAbsoluteAdjunction r p ≃ₗ[A r] Module.Dual (A r) B := by
  let : Module (A r) (actualMonogenicAbsoluteAdjunction r p) :=
    actualMonogenicAbsoluteAdjunctionGround r p
  let : Module (A r) (actualMonogenicRelativeAdjunction p) :=
    actualMonogenicRelativeAdjunctionGround p
  let : IsScalarTower (A r) (P r) (actualMonogenicAbsoluteAdjunction r p) :=
    IsScalarTower.of_compHom _ _ _
  let : IsScalarTower (A r) (P r) (actualMonogenicRelativeAdjunction p) :=
    IsScalarTower.of_compHom _ _ _
  exact ((actualMonogenicAbsoluteRelativeAdjunction hp).restrictScalars (A r)).trans
    (actualMonogenicChartAdjunctionDual hp e)

set_option maxRecDepth 4000 in
/-- The actual absolute adjunction class has exactly the normalized
finite-dual evaluation on the original algebra. -/
theorem actualMonogenicAbsoluteAdjunctionDual_connecting (a : P r) (b : B) :
    letI := actualMonogenicAbsoluteAdjunctionGround r p
    letI := actualFiniteAlgebraDualModule (R := A r) (B := B)
    actualMonogenicAbsoluteAdjunctionDual hp e
      (connecting (P r) p (actualMonogenicAmbientTop r) hp.isRegular
        (a • actualMonogenicAmbientVolume r)) b =
      actualMonogenicChartDualFrame hp e (e (AdjoinRoot.mk p a)) b := by
  change actualMonogenicChartAdjunctionDual hp e
    (actualMonogenicAbsoluteRelativeAdjunction hp
      (connecting (P r) p (actualMonogenicAmbientTop r) hp.isRegular
        (a • actualMonogenicAmbientVolume r))) b = _
  rw [actualMonogenicAbsoluteRelativeAdjunction_connecting,
    actualMonogenicChartAdjunctionDual_connecting]

end WP.AlgebraicGeometry
