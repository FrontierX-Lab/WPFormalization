import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceDenominator
/-! Clearing the relative trace denominator and specializing it on an entire fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R B S : Type} [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
    [Module.Finite R B] [Free R B]

theorem generic_trace (M : Submonoid R) [IsLocalization M S]
    (hi : Injective (algebraMap R S)) {q : B} (h : Clears S ((1 : S) ⊗ₜ[R] q))
    (f : Dual R B) :
    ∃ (a : M) (x : B), Algebra.traceForm R B x =
      (a : R) • f.comp (LinearMap.mulLeft R q) := by
  let g := (Algebra.TensorProduct.rid R S S).toLinearMap.comp (f.baseChange S)
  obtain ⟨u,hu⟩ := h g
  obtain ⟨⟨x,a⟩,hx⟩ := IsLocalizedModule.surj M (TensorProduct.mk R S B 1) u
  change (a : R) • u = (1 : S) ⊗ₜ[R] x at hx
  refine ⟨a,x,LinearMap.ext fun b => ?_⟩
  apply hi
  change algebraMap R S (Algebra.trace R B (x * b)) =
    algebraMap R S ((a : R) * f (q * b))
  have ht : algebraMap R S (Algebra.trace R B (x * b)) =
      Algebra.trace S (S ⊗[R] B) (((1 : S) ⊗ₜ[R] x) * (1 ⊗ₜ[R] b)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.trace_apply,
      Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]
  rw [ht, ← hx, smul_mul_assoc, ← IsScalarTower.algebraMap_smul S,
    map_smul, hu, Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul, map_mul]
  apply congrArg (algebraMap R S a * ·)
  unfold g
  rw [LinearMap.comp_apply,LinearMap.baseChange_tmul]
  change Algebra.TensorProduct.rid R S S (1 ⊗ₜ[R] f (q * b)) = _
  rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
