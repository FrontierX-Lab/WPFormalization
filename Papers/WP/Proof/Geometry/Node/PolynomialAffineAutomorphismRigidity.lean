import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Genuine polynomial algebra automorphisms have linear image of X.
Fixing the two actual affine coordinate values forces the identity. -/
noncomputable section
namespace WP.Geometry.PolynomialAutomorphism
open Polynomial
variable {K : Type*} [Field K]

theorem apply_eq_comp (e : K[X] ≃ₐ[K] K[X]) (p : K[X]) : e p = p.comp (e X) := by
  have he : e.toAlgHom = Polynomial.aeval (e X) := Polynomial.algHom_ext (by simp)
  exact AlgHom.congr_fun he p

theorem inverse_comp (e : K[X] ≃ₐ[K] K[X]) : (e X).comp (e.symm X) = X := by
  rw [← apply_eq_comp e.symm, AlgEquiv.symm_apply_apply]

theorem image_X_natDegree (e : K[X] ≃ₐ[K] K[X]) : (e X).natDegree = 1 := by
  have h := congrArg Polynomial.natDegree (inverse_comp e)
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at h
  exact Nat.eq_one_of_mul_eq_one_right h

theorem eq_refl_of_eval_zero_one (e : K[X] ≃ₐ[K] K[X])
    (h0 : Polynomial.eval 0 (e X) = 0) (h1 : Polynomial.eval 1 (e X) = 1) :
    e = AlgEquiv.refl := by
  have hp := Polynomial.eq_X_add_C_of_natDegree_le_one (image_X_natDegree e).le
  have hc0 : (e X).coeff 0 = 0 := by
    have hz := (congrArg (Polynomial.eval 0) hp).symm.trans h0
    simpa only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add] using hz
  have hc1 : (e X).coeff 1 = 1 := by
    have ho := (congrArg (Polynomial.eval 1) hp).symm.trans h1
    simpa only [eval_add, eval_mul, eval_C, eval_X, mul_one, hc0, add_zero] using ho
  apply AlgEquiv.coe_toAlgHom_injective
  apply Polynomial.algHom_ext
  change e X = X
  rw [hp, hc0, hc1]
  simp
end WP.Geometry.PolynomialAutomorphism
