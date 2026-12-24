import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Exact reduction of the actual completed stalk modulo powers of its maximal ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing

namespace WP.AlgebraicGeometry

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The kernel of evaluation at level `n` is the `n`th power of the actual completed maximal ideal. -/
theorem localCompletion_eval_kernel (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ (maximalIdeal R) n).toRingHom =
      maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n := by
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
  ext x
  change AdicCompletion.evalₐ (maximalIdeal R) n x = 0 ↔ _
  rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (Ideal.fg_of_isNoetherianRing (maximalIdeal R))]
  change _ ↔ AdicCompletion.eval (maximalIdeal R) R n x = 0
  have htop : maximalIdeal R ^ n * ⊤ = maximalIdeal R ^ n := Ideal.mul_top _
  have hInjective : Function.Injective (Ideal.Quotient.factor (le_of_eq htop)) := by
    simpa [RingHom.injective_iff_ker_eq_bot, Ideal.Quotient.factor_ker] using
      Ideal.map_mk_eq_bot_of_le (le_of_eq htop.symm)
  rw [← AdicCompletion.factor_eval_eq_evalₐ (maximalIdeal R) x (le_of_eq htop)]
  exact map_eq_zero_iff _ hInjective

/-- Reduction of an actual completion by a maximal-ideal power is the corresponding actual reduction before completion. -/
def localCompletionQuotientPowerEquiv (n : ℕ) :
    (AdicCompletion (maximalIdeal R) R ⧸ maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n) ≃ₐ[R]
      R ⧸ maximalIdeal R ^ n :=
  (Ideal.quotientEquivAlgOfEq R (localCompletion_eval_kernel R n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (AdicCompletion.surjective_evalₐ (maximalIdeal R) n))

/-- Reduction of a coefficient from the original local ring gives its original residue class. -/
theorem localCompletionQuotientPowerEquiv_mk (n : ℕ) (r : R) :
    localCompletionQuotientPowerEquiv R n
      (Ideal.Quotient.mk _ (algebraMap R (AdicCompletion (maximalIdeal R) R) r)) = Ideal.Quotient.mk _ r := by
  have h := (localCompletionQuotientPowerEquiv R n).commutes r
  rw [IsScalarTower.algebraMap_apply R (AdicCompletion (maximalIdeal R) R)
    (AdicCompletion (maximalIdeal R) R ⧸ maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n)] at h
  simpa only [Ideal.Quotient.algebraMap_eq] using h

end WP.AlgebraicGeometry
