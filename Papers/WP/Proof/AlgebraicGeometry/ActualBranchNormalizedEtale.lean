import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizedParameter

/-! A regular parameter gives an étale projection to the affine line near the chosen point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial IsLocalRing

variable {K D : Type} [Field K] [CharZero K] [CommRing D] [IsDomain D]
    [Algebra K[X] D] [Algebra.FiniteType K[X] D]

omit [IsDomain D] in
theorem parameter_unramified (m : Ideal D) [m.IsMaximal]
    (ht : Ideal.span {algebraMap D (Localization.AtPrime m) (algebraMap K[X] D X)} =
      maximalIdeal (Localization.AtPrime m)) : Algebra.IsUnramifiedAt K[X] m := by
  let p := m.under K[X]
  let A := Localization.AtPrime m
  have : m.LiesOver p := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p m
  have : Algebra.FiniteType K[X] m.ResidueField :=
    Algebra.FiniteType.trans (S := D) inferInstance inferInstance
  have : Algebra.FiniteType p.ResidueField m.ResidueField :=
    Algebra.FiniteType.of_restrictScalars_finiteType K[X] _ _
  have : Module.Finite p.ResidueField m.ResidueField :=
    finite_of_finite_type_of_isJacobsonRing _ _
  have : CharZero p.ResidueField :=
    charZero_of_injective_algebraMap (algebraMap K p.ResidueField).injective
  apply (Algebra.isUnramifiedAt_iff_map_eq K[X] p m).mpr
  refine ⟨inferInstance, le_antisymm ?_ ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    apply Ideal.mem_comap.mpr
    rw [IsScalarTower.algebraMap_apply K[X] D A]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A m _).mpr hx
  · have hh : algebraMap K[X] D X ∈ m := by
      apply (IsLocalization.AtPrime.to_map_mem_maximal_iff A m _).mp
      rw [← ht]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [← ht, Ideal.span_le, Set.singleton_subset_iff,
      ← IsScalarTower.algebraMap_apply K[X] D A]
    exact Ideal.mem_map_of_mem _ (show X ∈ p from hh)

theorem parameter_etale (m : Ideal D) [m.IsMaximal]
    (hi : Function.Injective (algebraMap K[X] D))
    (ht : Ideal.span {algebraMap D (Localization.AtPrime m) (algebraMap K[X] D X)} =
      maximalIdeal (Localization.AtPrime m)) :
    ∃ f ∉ m, Algebra.Etale K[X] (Localization.Away f) := by
  have : Module.IsTorsionFree K[X] D := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Algebra.FinitePresentation K[X] D :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsUnramifiedAt K[X] m := parameter_unramified m ht
  have : Algebra.IsEtaleAt K[X] m := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat m
  exact Algebra.exists_etale_of_isEtaleAt m

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
