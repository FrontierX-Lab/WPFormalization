import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! The reciprocal automorphism of the actual polynomial fraction field.
Its action on constants and on the actual polynomial coordinate is proved. -/
noncomputable section
namespace WP.Geometry.PolynomialFractionReciprocal
open Polynomial
variable (K : Type*) [Field K]

abbrev F := FractionRing K[X]
def coordinate : F K := algebraMap K[X] (F K) X

theorem coordinate_transcendental : Transcendental K (coordinate K) := by
  rw [transcendental_iff_injective]
  have h : (aeval (coordinate K)).toRingHom = algebraMap K[X] (F K) := by
    apply Polynomial.ringHom_ext'
    · ext c
      change aeval (coordinate K) (C c) = _
      rw [aeval_C]
      exact IsScalarTower.algebraMap_apply K K[X] (F K) c
    · simp [coordinate]
  intro p q hpq
  exact IsFractionRing.injective K[X] (F K) (by
    change (aeval (coordinate K)).toRingHom p = (aeval (coordinate K)).toRingHom q at hpq
    rwa [h] at hpq)

theorem reciprocal_injective : Function.Injective (aeval (R := K) (coordinate K)⁻¹) := by
  apply transcendental_iff_injective.mp
  intro h
  exact coordinate_transcendental K (IsAlgebraic.inv_iff.mp h)

def reciprocalHom : F K →ₐ[K] F K :=
  IsFractionRing.liftAlgHom (reciprocal_injective K)

@[simp] theorem reciprocalHom_polynomial (p : K[X]) :
    reciprocalHom K (algebraMap K[X] (F K) p) = aeval (coordinate K)⁻¹ p :=
  IsFractionRing.lift_algebraMap (reciprocal_injective K) p

@[simp] theorem reciprocalHom_coordinate : reciprocalHom K (coordinate K) = (coordinate K)⁻¹ := by
  simp [coordinate, reciprocalHom_polynomial]

theorem reciprocalHom_twice (z : F K) : reciprocalHom K (reciprocalHom K z) = z := by
  have h : (reciprocalHom K).toRingHom.comp (reciprocalHom K).toRingHom = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := K[X])
    have hp : ((reciprocalHom K).toRingHom.comp (reciprocalHom K).toRingHom).comp
        (algebraMap K[X] (F K)) = algebraMap K[X] (F K) := by
      apply Polynomial.ringHom_ext'
      · ext c
        change reciprocalHom K (reciprocalHom K (algebraMap K[X] (F K) (algebraMap K K[X] c))) =
          algebraMap K[X] (F K) (algebraMap K K[X] c)
        rw [← IsScalarTower.algebraMap_apply K K[X] (F K) c, AlgHom.commutes, AlgHom.commutes]
      · change reciprocalHom K (reciprocalHom K (coordinate K)) = coordinate K
        simp
    exact fun p => RingHom.congr_fun hp p
  exact RingHom.congr_fun h z

def reciprocal : F K ≃ₐ[K] F K where
  __ := reciprocalHom K
  invFun := reciprocalHom K
  left_inv := reciprocalHom_twice K
  right_inv := reciprocalHom_twice K

@[simp] theorem reciprocal_coordinate : reciprocal K (coordinate K) = (coordinate K)⁻¹ :=
  reciprocalHom_coordinate K

@[simp] theorem reciprocal_twice (z : F K) : reciprocal K (reciprocal K z) = z :=
  reciprocalHom_twice K z

end WP.Geometry.PolynomialFractionReciprocal
