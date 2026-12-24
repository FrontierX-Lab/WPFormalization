import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceChartReduction
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Free bases lifting across a valuation fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B]

variable [IsLocalRing R] [Nontrivial S] [Module.Finite R B]
    (hs : Surjective (algebraMap R S))

include hs in
theorem lift_surjective {M : Type} [AddCommGroup M] [Module R M] (f : M →ₗ[R] B)
    (h : ∀ x : S ⊗[R] B, ∃ z, (1 : S) ⊗ₜ[R] f z = x) : Surjective f := by
  let j := Algebra.ofId R S
  let I := RingHom.ker j
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := j) hs
  have hj : I ≤ (⊥ : Ideal R).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    apply IsLocalRing.le_maximalIdeal
    intro he
    have hx : (1 : R) ∈ I := he.symm ▸ (Submodule.mem_top)
    exact one_ne_zero ((map_one j).symm.trans (RingHom.mem_ker.mp hx))
  apply f.surjective_of_surjective_comp_mkQ I hj
  intro z
  obtain ⟨b,rfl⟩ := (I • (⊤ : Submodule R B)).mkQ_surjective z
  obtain ⟨y,hy⟩ := h (1 ⊗ₜ[R] b)
  refine ⟨y,?_⟩
  apply (quotTensorEquivQuotSMul B I).symm.injective
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,
    quotTensorEquivQuotSMul_symm_mk,quotTensorEquivQuotSMul_symm_mk]
  have he := congrArg (e.symm.toLinearMap.rTensor B) hy
  rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul] at he
  change e.symm 1 ⊗ₜ[R] f y = e.symm 1 ⊗ₜ[R] b at he
  rwa [map_one] at he

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
