import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizationFree

/-! A regular parameter in a Dedekind chart of a normalized curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial IsLocalRing

variable {K D : Type} [Field K] [CommRing D]

theorem maximal_nonzero [Algebra K D] [Algebra.FiniteType K D]
    (f : K[X] →ₐ[K] D) (hf : Function.Injective f) (m : Ideal D) [m.IsMaximal] :
    m ≠ ⊥ := by
  have : Algebra.FiniteType K m.ResidueField :=
    Algebra.FiniteType.trans (S := D) inferInstance inferInstance
  have : Module.Finite K m.ResidueField := finite_of_finite_type_of_isJacobsonRing K _
  intro h
  let g := IsScalarTower.toAlgHom K D m.ResidueField
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact (show x ∈ (⊥ : Ideal D) from h ▸ Ideal.algebraMap_residueField_eq_zero.mp hx)
  have : Module.Finite K K[X] :=
    Module.Finite.of_injective (g.comp f).toLinearMap (hg.comp hf)
  exact transcendental_X K (IsAlgebraic.of_finite K X)

theorem dedekind_parameter [IsDedekindDomain D] (m : Ideal D) [m.IsPrime] (hm : m ≠ ⊥) :
    ∃ t : D, t ≠ 0 ∧ t ∈ m ∧
      Ideal.span {algebraMap D (Localization.AtPrime m) t} =
        maximalIdeal (Localization.AtPrime m) := by
  let A := Localization.AtPrime m
  have : IsDedekindDomain A := IsLocalization.isDedekindDomain D m.primeCompl_le_nonZeroDivisors A
  have : (maximalIdeal A).IsPrincipal := maximalIdeal_isPrincipal_of_isDedekindDomain A
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal (maximalIdeal A)
  obtain ⟨⟨t, u⟩, hu⟩ := IsLocalization.surj m.primeCompl x
  have ht : Ideal.span {algebraMap D A t} = maximalIdeal A := by
    change x * algebraMap D A u = algebraMap D A t at hu
    rw [← hu, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units A u)]
    exact hx.symm
  refine ⟨t, ?_, ?_, ht⟩
  · rintro rfl
    rw [map_zero, Ideal.span_singleton_eq_bot.mpr rfl,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal m A] at ht
    exact hm ((Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective A m.primeCompl_le_nonZeroDivisors)).mp ht.symm)
  · apply (IsLocalization.AtPrime.to_map_mem_maximal_iff A m t).mp
    rw [← ht]
    exact Ideal.subset_span (Set.mem_singleton _)

theorem parameter_injective [IsDomain D] [Algebra K D] (m : Ideal D) [m.IsPrime]
    {t : D} (ht : t ≠ 0) (hm : t ∈ m) : Function.Injective (aeval (R := K) t) := by
  let f := (aeval (R := K) t).toRingHom
  have he : f X = t := aeval_X t
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  by_contra h
  have hmax := (RingHom.ker_isPrime f).isMaximal_of_ne_bot h
  have hl : RingHom.ker f ≤ m.comap f := by
    intro x hx
    change f x = 0 at hx
    exact Ideal.mem_comap.mpr (hx.symm ▸ m.zero_mem)
  have hX : X ∈ RingHom.ker f := by
    rw [hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hl]
    exact Ideal.mem_comap.mpr (by rw [he]; exact hm)
  exact ht (he.symm.trans hX)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
