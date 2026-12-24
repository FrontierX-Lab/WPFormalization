import Papers.WP.Proof.External.Classical.ActualPrimeGenericDifference

/-! Passing from a prime coordinate difference to an integral incidence square. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

variable [Algebra K[X] A] [IsScalarTower K K[X] A]

local notation "x₀" => algebraMap K[X] A Polynomial.X
local notation "π" => Algebra.TensorProduct.mapOfCompatibleSMul K[X] K K[X] A A
local notation "I₀" => Ideal.span {difference K x₀}

/-- The single relation forces polynomial balancing in the quotient, over
arbitrary coefficient rings. -/
theorem incidence_balance (p : K[X]) :
    difference K (algebraMap K[X] A p) ∈ I₀ := by
  let q := Ideal.Quotient.mkₐ K I₀
  let i := IsScalarTower.toAlgHom K K[X] A
  let f : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeLeft
  let g : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeRight
  have h : q.comp (f.comp i) = q.comp (g.comp i) := by
    apply Polynomial.algHom_ext
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h p)

theorem incidence_balance_kernel : RingHom.ker (π).toRingHom = I₀ := by
  apply le_antisymm
  · intro z hz
    have he : z ∈ (TensorProduct.mapOfCompatibleSMul K[X] K K[X] A A).ker := hz
    clear hz
    rw [TensorProduct.AlgebraTensorModule.ker_mapOfCompatibleSMul] at he
    induction he using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, u, v, rfl⟩ := hz
      have hm := (I₀).mul_mem_right (u ⊗ₜ[K] v) (incidence_balance (A := A) p)
      simp only [difference, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hm
      rw [Algebra.smul_def, Algebra.smul_def]
      exact hm
    | zero => exact (I₀).zero_mem
    | add _ _ _ _ ih jh => exact (I₀).add_mem ih jh
    | smul r z _ ih =>
      rw [Algebra.smul_def]
      exact (I₀).mul_mem_left _ ih
  · rw [Ideal.span_singleton_le_iff_mem]
    change π (difference K x₀) = 0
    rw [difference, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
      Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
      ← Algebra.TensorProduct.algebraMap_apply,
      ← Algebra.TensorProduct.algebraMap_apply', sub_self]

/-- The self-product over the parameter and the value is integral. -/
theorem incidence_square_domain (h : (I₀).IsPrime) : IsDomain (A ⊗[K[X]] A) := by
  let e := RingHom.quotientKerEquivOfSurjective (f := (π).toRingHom)
    (Algebra.TensorProduct.mapOfCompatibleSMul_surjective K[X] K K[X] A A)
  have hk : (RingHom.ker (π).toRingHom).IsPrime := by
    rw [incidence_balance_kernel]
    exact h
  exact Function.Injective.isDomain e.symm e.symm.injective

end WP.NefFoundations.Hyperplane
