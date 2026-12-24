import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicDualizingFunctional
import Papers.WP.Proof.Geometry.Node.RegularHypersurfaceNativeExt
import Mathlib.RingTheory.Kaehler.Polynomial

/-! In a genuine monic hypersurface chart the native adjunction line
is the relative dual, with the original residue generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial KaehlerDifferential
open WP.Geometry.HypersurfaceExt

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [Nontrivial R] {f : R[X]} (hf : f.Monic)

local notation "P" => Polynomial R
local notation "B" => AdjoinRoot f
local notation "Q" => quotientRing P f
local notation "N" => Ω[P⁄R]

/-- The native relative degree-one adjunction line on the actual
polynomial hypersurface of the original monic equation. -/
abbrev actualMonogenicRelativeAdjunction (f : R[X]) :=
  nativeExtOne (Polynomial R) f Ω[Polynomial R⁄R]

/-- The ground coefficient action on the stock native adjunction group. -/
@[instance_reducible]
def actualMonogenicRelativeAdjunctionGround (f : R[X]) :
    Module R (actualMonogenicRelativeAdjunction f) :=
  Module.compHom _ (Polynomial.C : R →+* Polynomial R)

private def nativeToQuotient :
    actualMonogenicRelativeAdjunction f ≃ₗ[P] Q :=
  (nativeCoefficientEquiv P f N P hf.isRegular
    (KaehlerDifferential.polynomialEquiv R)).trans (nativeUnitEquiv P f hf.isRegular).symm

/-- The monic hypersurface's original native Ext is the genuine finite
relative module dual over its ground ring. -/
def actualMonogenicRelativeAdjunctionDual :
    letI := actualMonogenicRelativeAdjunctionGround f
    actualMonogenicRelativeAdjunction f ≃ₗ[R] Module.Dual R B := by
  let : Module R (actualMonogenicRelativeAdjunction f) := actualMonogenicRelativeAdjunctionGround f
  let : IsScalarTower R P (actualMonogenicRelativeAdjunction f) :=
    IsScalarTower.of_compHom R P _
  let e : Q ≃ₗ[R] B := by
    refine { AddEquiv.refl _ with map_smul' := ?_ }
    intro a b
    rfl
  exact ((nativeToQuotient hf).restrictScalars R).trans (e.trans (actualMonogenicDualizingEquiv hf))

/-- The native class of (dx/f) in the original monic resolution evaluates
by the true top coefficient of the monic remainder. -/
theorem actualMonogenicRelativeAdjunctionDual_connecting (a : P) (b : B) :
    letI := actualMonogenicRelativeAdjunctionGround f
    actualMonogenicRelativeAdjunctionDual hf
      (connecting P f N hf.isRegular (a • D R P X)) b =
      actualMonogenicDualizingFunctional hf (AdjoinRoot.mk f a * b) := by
  let : Module R (actualMonogenicRelativeAdjunction f) := actualMonogenicRelativeAdjunctionGround f
  have h : KaehlerDifferential.polynomialEquiv R (a • D R P X) = a := by
    rw [map_smul]
    have he : KaehlerDifferential.polynomialEquiv R (D R P X) = 1 := by
      rw [← (KaehlerDifferential.polynomialEquiv R).apply_symm_apply 1,
        KaehlerDifferential.polynomialEquiv_symm, one_smul]
    rw [he, smul_eq_mul, mul_one]
  change actualMonogenicDualizingEquiv hf
    (nativeToQuotient hf (connecting P f N hf.isRegular (a • D R P X))) b = _
  rw [actualMonogenicDualizingEquiv_apply]
  unfold nativeToQuotient
  rw [LinearEquiv.trans_apply, nativeCoefficientEquiv_connecting, h,
    ← nativeUnitEquiv_mk, LinearEquiv.symm_apply_apply]
  rfl

section Separable

variable {K : Type} [Field K] {p : K[X]} (hp : p.Monic)
    [Fact (Irreducible p)] [Algebra.IsSeparable K (AdjoinRoot p)]

set_option maxRecDepth 4000 in
/-- The original monic Ext generator over a separable field is evaluated by
the actual field trace against the inverse equation derivative. -/
theorem actualMonogenicRelativeAdjunctionDual_generator_trace (b : AdjoinRoot p) :
    letI := actualMonogenicRelativeAdjunctionGround p
    actualMonogenicRelativeAdjunctionDual hp
      (connecting (Polynomial K) p Ω[Polynomial K⁄K] hp.isRegular (D K (Polynomial K) X)) b =
      Algebra.trace K (AdjoinRoot p) (b / aeval (AdjoinRoot.root p) p.derivative) := by
  let : Module K (actualMonogenicRelativeAdjunction p) := actualMonogenicRelativeAdjunctionGround p
  have h := actualMonogenicRelativeAdjunctionDual_connecting hp 1 b
  rw [one_smul, map_one, one_mul] at h
  exact h.trans (actualMonogenicDualizingFunctional_eq_trace_div_derivative hp b)

end Separable

end WP.AlgebraicGeometry
