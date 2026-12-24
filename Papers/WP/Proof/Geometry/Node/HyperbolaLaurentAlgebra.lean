import Papers.WP.Proof.Geometry.Node.NodeCoordinateKernel
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.Analysis.Complex.Basic

/-! The genuine hyperbola coordinate ring K[X,Y]/(XY-c), for nonzero c,
identified with Mathlib's actual Laurent polynomial ring. The geometric
inner-X algebra here is the coefficient inclusion, not the smoothing T action.
-/
noncomputable section
namespace WP.Geometry.Hyperbola
open Polynomial NodeAlgebra
open scoped Polynomial.Bivariate LaurentPolynomial

variable (K : Type*) [Field K]

def equation (c : K) : K[X][Y] := innerX K * outerY K - C (C c)
def equationIdeal (c : K) : Ideal K[X][Y] := Ideal.span {equation K c}
abbrev CoordinateRing (c : K) := K[X][Y] ⧸ equationIdeal K c

def scaleOuter (c : K) (hc : c ≠ 0) : K[X][Y] ≃ₐ[K[X]] K[X][Y] :=
  Polynomial.algEquivOfCompEqX (C (C c) * Y) (C (C c⁻¹) * Y)
    (by
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
      simp [hc])
    (by
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
      simp [hc])

@[simp] theorem scaleOuter_C (c : K) (hc : c ≠ 0) (p : K[X]) :
    scaleOuter K c hc (C p) = C p := (scaleOuter K c hc).commutes p

@[simp] theorem scaleOuter_Y (c : K) (hc : c ≠ 0) :
    scaleOuter K c hc Y = C (C c) * Y := Polynomial.aeval_X _

theorem scaleOuter_equation (c : K) (hc : c ≠ 0) :
    scaleOuter K c hc (equation K c) = C (C c) * equation K 1 := by
  simp only [equation, innerX, outerY, map_sub, map_mul, scaleOuter_C, scaleOuter_Y]
  simp only [map_one]
  ring

theorem map_equationIdeal (c : K) (hc : c ≠ 0) :
    (equationIdeal K c).map (scaleOuter K c hc).toRingHom = equationIdeal K 1 := by
  rw [equationIdeal, Ideal.map_span, Set.image_singleton]
  change Ideal.span {scaleOuter K c hc (equation K c)} = equationIdeal K 1
  rw [scaleOuter_equation]
  have hu : IsUnit (C (C c) : K[X][Y]) :=
    ((isUnit_iff_ne_zero.mpr hc).map (Polynomial.C : K →+* K[X])).map
      (Polynomial.C : K[X] →+* K[X][Y])
  exact Ideal.span_singleton_mul_left_unit hu _

def scaleQuotientEquiv (c : K) (hc : c ≠ 0) :
    CoordinateRing K c ≃ₐ[K[X]] CoordinateRing K 1 :=
  Ideal.quotientEquivAlg (equationIdeal K c) (equationIdeal K 1) (scaleOuter K c hc)
    (map_equationIdeal K c hc).symm

def unitQuotientAdjoinEquiv :
    CoordinateRing K 1 ≃ₐ[K[X]] AdjoinRoot (C (X : K[X]) * Y - 1) :=
  Ideal.quotientEquivAlgOfEq K[X] (by simp [equationIdeal, equation, innerX, outerY])

/-- A localization-based identification of the actual geometric quotient ring. -/
def quotientLaurentEquivOverX (c : K) (hc : c ≠ 0) :
    CoordinateRing K c ≃ₐ[K[X]] LaurentPolynomial K :=
  (scaleQuotientEquiv K c hc).trans <| (unitQuotientAdjoinEquiv K).trans <|
    (Localization.awayEquivAdjoin (X : K[X])).symm.trans
      (IsLocalization.algEquiv (Submonoid.powers (X : K[X]))
        (Localization.Away (X : K[X])) (LaurentPolynomial K))

local instance laurentScalarTower : IsScalarTower K K[X] (LaurentPolynomial K) :=
  IsScalarTower.of_algebraMap_eq (fun c => by
    change LaurentPolynomial.C c = Polynomial.toLaurent (C c)
    simp)

def quotientLaurentEquiv (c : K) (hc : c ≠ 0) :
    CoordinateRing K c ≃ₐ[K] LaurentPolynomial K :=
  (quotientLaurentEquivOverX K c hc).restrictScalars K

@[simp] theorem quotientLaurentEquiv_x (c : K) (hc : c ≠ 0) :
    quotientLaurentEquiv K c hc (Ideal.Quotient.mk (equationIdeal K c) (innerX K)) =
      LaurentPolynomial.T 1 := by
  have h := (quotientLaurentEquivOverX K c hc).commutes (X : K[X])
  change quotientLaurentEquivOverX K c hc
    (Ideal.Quotient.mk (equationIdeal K c) (innerX K)) =
      algebraMap K[X] (LaurentPolynomial K) X at h
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X] at h
  exact h

theorem coordinate_relation (c : K) :
    Ideal.Quotient.mk (equationIdeal K c) (innerX K) *
      Ideal.Quotient.mk (equationIdeal K c) (outerY K) =
        algebraMap K (CoordinateRing K c) c := by
  have h : Ideal.Quotient.mk (equationIdeal K c) (equation K c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change Ideal.Quotient.mk _ (innerX K * outerY K - C (C c)) = 0 at h
  rw [map_sub, map_mul] at h
  exact sub_eq_zero.mp h

@[simp] theorem quotientLaurentEquiv_y (c : K) (hc : c ≠ 0) :
    quotientLaurentEquiv K c hc (Ideal.Quotient.mk (equationIdeal K c) (outerY K)) =
      LaurentPolynomial.C c * LaurentPolynomial.T (-1) := by
  have h := congrArg (quotientLaurentEquiv K c hc) (coordinate_relation K c)
  rw [map_mul, quotientLaurentEquiv_x, AlgEquiv.commutes] at h
  calc
    _ = LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 *
        quotientLaurentEquiv K c hc (Ideal.Quotient.mk (equationIdeal K c) (outerY K))) := by
      simp [← mul_assoc]
    _ = LaurentPolynomial.T (-1) * LaurentPolynomial.C c := by rw [h]; rfl
    _ = _ := mul_comm _ _

end WP.Geometry.Hyperbola
