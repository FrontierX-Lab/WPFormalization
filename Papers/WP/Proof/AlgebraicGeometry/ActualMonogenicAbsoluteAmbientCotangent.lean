import Papers.WP.Proof.AlgebraicGeometry.ActualLocalizedPolynomialCotangent
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.RingHom.Etale

/-! The actual monic projection ambient has its ordered two-coordinate
absolute cotangent basis after the genuine coefficient localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {K : Type} [CommRing K]

private abbrev A (K : Type) [CommRing K] := MvPolynomial (Fin 2) K
private abbrev P₀ (K : Type) [CommRing K] := Polynomial (Polynomial K)
private abbrev P (r : K[X]) := Polynomial (Localization.Away r)

private def planePolynomialEquiv (K : Type) [CommRing K] : A K ≃ₐ[K] P₀ K :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

/-- The original two absolute affine coordinates on the localized
monic ambient algebra. The outer coordinate is first. -/
def actualMonogenicAmbientCoordinateMap (r : K[X]) : A K →ₐ[K] P r :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K K[X] (Localization.Away r))).comp
    (planePolynomialEquiv K).toAlgHom

/-- The first coordinate on the actual ambient chart is its outer
polynomial variable. -/
theorem actualMonogenicAmbientCoordinateMap_zero (r : K[X]) :
    actualMonogenicAmbientCoordinateMap r (MvPolynomial.X 0) = Polynomial.X := by
  rw [actualMonogenicAmbientCoordinateMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    planePolynomialEquiv, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  simp

/-- The second coordinate is the original line variable viewed after
coefficient localization. -/
theorem actualMonogenicAmbientCoordinateMap_one (r : K[X]) :
    actualMonogenicAmbientCoordinateMap r (MvPolynomial.X 1) =
      Polynomial.C (algebraMap K[X] (Localization.Away r) Polynomial.X) := by
  rw [actualMonogenicAmbientCoordinateMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    planePolynomialEquiv, AlgEquiv.trans_apply]
  have h : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h, MvPolynomial.finSuccEquiv_X_succ]
  simp

private instance monogenicPlaneAmbientAlgebra (r : K[X]) : Algebra (A K) (P r) :=
  (actualMonogenicAmbientCoordinateMap r).toRingHom.toAlgebra

private instance monogenicPlaneAmbientTower (r : K[X]) : IsScalarTower K (A K) (P r) :=
  IsScalarTower.of_algebraMap_eq fun x => ((actualMonogenicAmbientCoordinateMap r).commutes x).symm

set_option maxHeartbeats 1300000 in
-- The actual ambient is an étale localization of the genuine two-variable polynomial algebra.
private theorem monogenicPlaneAmbient_formallyEtale (r : K[X]) :
    Algebra.FormallyEtale (A K) (P r) := by
  let S := Localization.Away r
  let e := planePolynomialEquiv K
  let : Algebra (A K) (P₀ K) := e.toRingHom.toAlgebra
  let : Algebra (P₀ K) (P r) := Polynomial.algebra K[X] S
  let : IsScalarTower (A K) (P₀ K) (P r) := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.Etale (A K) (P₀ K) :=
    RingHom.etale_algebraMap.mp (RingHom.Etale.of_bijective e.bijective)
  let : IsLocalization ((Submonoid.powers r).map Polynomial.C) (P r) :=
    Polynomial.isLocalization (Submonoid.powers r) S
  let : Algebra.FormallyEtale (P₀ K) (P r) :=
    Algebra.FormallyEtale.of_isLocalization ((Submonoid.powers r).map Polynomial.C)
  exact Algebra.FormallyEtale.comp (A K) (P₀ K) (P r)

/-- The original two polynomial differentials freely generate the
actual absolute cotangent of the localized monic ambient algebra. -/
def actualMonogenicAmbientCotangentBasis (r : K[X]) :
    Module.Basis (Fin 2) (P r) Ω[P r⁄K] := by
  let : Algebra.FormallyEtale (A K) (P r) := monogenicPlaneAmbient_formallyEtale r
  exact ((KaehlerDifferential.mvPolynomialBasis K (Fin 2)).baseChange (P r)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (A K) (P r))

/-- The actual cotangent basis retains both original coordinate
differentials, in their given order. -/
theorem actualMonogenicAmbientCotangentBasis_coordinate (r : K[X]) (i : Fin 2) :
    actualMonogenicAmbientCotangentBasis r i =
      D K (P r) (actualMonogenicAmbientCoordinateMap r (MvPolynomial.X i)) := by
  let : Algebra.FormallyEtale (A K) (P r) := monogenicPlaneAmbient_formallyEtale r
  change (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (A K) (P r))
    (((KaehlerDifferential.mvPolynomialBasis K (Fin 2)).baseChange (P r)) i) = _
  rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (A K) (P r)
  apply e.symm.injective
  rw [show KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (A K) (P r) = e from rfl,
    LinearEquiv.symm_apply_apply]
  change _ = (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (A K) (P r)).symm
    (D K (P r) (algebraMap (A K) (P r) (MvPolynomial.X i)))
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

end WP.AlgebraicGeometry
