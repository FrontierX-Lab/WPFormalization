import Papers.WP.Proof.External.Classical.ActualIndependentHyperplaneFiber

/-! The tensor fiber is cut out by one equation for the value parameter. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] [Algebra R E] [Algebra R B]
  [Algebra R[X] E] [Algebra R[X] B] [IsScalarTower R R[X] E] [IsScalarTower R R[X] B]

local notation "e₀" => algebraMap R[X] E
local notation "b₀" => algebraMap R[X] B
local notation "x₀" => Polynomial.X (R := R)
local notation "π" => Algebra.TensorProduct.mapOfCompatibleSMul R[X] R R[X] E B

/-- The ideal of a fiber over a polynomial parameter is prime whenever the
corresponding tensor algebra is a domain. -/
theorem value_equation_prime [IsDomain (E ⊗[R[X]] B)] :
    (Ideal.span {e₀ x₀ ⊗ₜ[R] (1 : B) - 1 ⊗ₜ[R] b₀ x₀}).IsPrime := by
  let I := Ideal.span {e₀ x₀ ⊗ₜ[R] (1 : B) - 1 ⊗ₜ[R] b₀ x₀}
  let q := Ideal.Quotient.mkₐ R I
  let f : E →ₐ[R] E ⊗[R] B := Algebra.TensorProduct.includeLeft
  let g : B →ₐ[R] E ⊗[R] B := Algebra.TensorProduct.includeRight
  have h : q.comp (f.comp (IsScalarTower.toAlgHom R R[X] E)) =
      q.comp (g.comp (IsScalarTower.toAlgHom R R[X] B)) := by
    apply Polynomial.algHom_ext
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  suffices I = RingHom.ker (π).toRingHom by
    change I.IsPrime
    rw [this]
    exact RingHom.ker_isPrime _
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    change π (e₀ x₀ ⊗ₜ[R] (1 : B) - 1 ⊗ₜ[R] b₀ x₀) = 0
    rw [map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
      Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
      ← Algebra.TensorProduct.algebraMap_apply,
      ← Algebra.TensorProduct.algebraMap_apply', sub_self]
  · intro z hz
    have he : z ∈ (TensorProduct.mapOfCompatibleSMul R[X] R R[X] E B).ker := hz
    clear hz
    rw [TensorProduct.AlgebraTensorModule.ker_mapOfCompatibleSMul] at he
    induction he using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, u, v, rfl⟩ := hz
      have hp : e₀ p ⊗ₜ[R] (1 : B) - 1 ⊗ₜ[R] b₀ p ∈ I :=
        Ideal.Quotient.eq.mp (DFunLike.congr_fun h p)
      have hm := I.mul_mem_right (u ⊗ₜ[R] v) hp
      rw [sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul] at hm
      rw [Algebra.smul_def, Algebra.smul_def]
      exact hm
    | zero => exact I.zero_mem
    | add _ _ _ _ ih jh => exact I.add_mem ih jh
    | smul r z _ ih =>
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ ih

end WP.NefFoundations.Hyperplane
