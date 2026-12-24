import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMonicInfinitesimalClassification

/-! The trace pairing computes infinitesimal deformations of a monic algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

abbrev TraceDefect (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :=
  (B →ₗ[R] R) ⧸ (Algebra.traceForm R B).range

namespace Monic

variable {p : R[X]} (hp : p.Monic)
local notation "A" => AdjoinRoot p
local notation "π" => AdjoinRoot.mkₐ p
local notation "σ" => AdjoinRoot.modByMonicHom hp

variable [Nontrivial R] (hpos : 0 < p.natDegree)

def derivativeQuotient :
    Deformations R A ≃ₗ[R] A ⧸ (LinearMap.mulLeft R (π (derivative p))).range :=
  (LinearMap.quotKerEquivOfSurjective _ (surjective hp hpos)).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_eq hp hpos))

theorem trace_formula :
    (actualMonogenicDualizingEquiv hp).toLinearMap.comp
      (LinearMap.mulLeft R (π (derivative p))) = Algebra.traceForm R A := by
  ext a b
  change actualMonogenicDualizingEquiv hp (π (derivative p) * a) b = _
  rw [actualMonogenicDualizingEquiv_apply, Algebra.traceForm_apply,
    actualMonogenic_trace_eq_coefficient_derivative hp, AdjoinRoot.aeval_eq, mul_assoc]
  rfl

/-- The cokernel of the genuine trace map, including ramified and nonreduced
fibres. No separability assumption is used in this equivalence. -/
def traceQuotient : Deformations R A ≃ₗ[R] TraceDefect R A :=
  (derivativeQuotient hp hpos).trans
    (Submodule.Quotient.equiv _ _ (actualMonogenicDualizingEquiv hp) (by
      rw [← LinearMap.range_comp, trace_formula]))

include hp in
theorem delta_injective (hi : Function.Injective (Algebra.traceForm R A)) :
    Function.Injective (delta R A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  let D := f.val.comp (π).toLinearMap
  have h (u v : R[X]) : D (u * v) = π u * D v + D u * π v := by
    have e := DFunLike.congr_fun (DFunLike.congr_fun (congrArg Subtype.val hf) (π u)) (π v)
    change π u * f.val (π v) + f.val (π u) * π v - f.val (π u * π v) = 0 at e
    change f.val (π (u * v)) = _
    rw [map_mul, ← sub_eq_zero.mp e]
    rfl
  have hz : D X = 0 := by
    apply hi
    rw [← trace_formula hp, map_zero, LinearMap.comp_apply]
    change actualMonogenicDualizingEquiv hp (π (derivative p) * D X) = 0
    rw [← derivation_on_polynomial π D h]
    change actualMonogenicDualizingEquiv hp (f.val (π p)) = 0
    rw [eq_zero, map_zero, map_zero]
  apply Subtype.ext
  ext a
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective a
  change D u = 0
  rw [derivation_on_polynomial π D h, hz, mul_zero]

end Monic

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
