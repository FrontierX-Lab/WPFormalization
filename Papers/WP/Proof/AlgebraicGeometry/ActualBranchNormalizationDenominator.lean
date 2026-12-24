import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizedFinite

/-! Clearing all denominators in the normalization by one nonzero scalar of the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors TensorProduct
open TensorProduct Polynomial

variable {R B C : Type} [CommRing R] [IsDomain R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
    [Algebra C (FractionRing B)] [IsIntegralClosure C B (FractionRing B)]
    [IsScalarTower B C (FractionRing B)] [Module.Finite R B]

theorem normalization_denominator [Module.Flat R B] [Module.Finite R C] :
    ∃ d : R, d ≠ 0 ∧
      ∀ c : C, d • c ∈ (IsScalarTower.toAlgHom R B C).toLinearMap.range := by
  classical
  let Q := FractionRing B
  let S := Algebra.algebraMapSubmonoid B R⁰
  let g := algebraMap C Q
  let M := (IsScalarTower.toAlgHom R B C).toLinearMap.range
  have : IsLocalization S Q := line_fractions R B Q
  obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := C))
  obtain ⟨⟨b, d, hd, rfl⟩, ht⟩ := IsLocalization.exist_integer_multiples S hs.toFinset g
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  intro c
  have hc : c ∈ Submodule.span R s := by rw [he]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => d • x ∈ M) ?_ ?_ ?_ ?_ hc
  · intro x hx
    obtain ⟨u, hu⟩ := ht x (hs.mem_toFinset.mpr hx)
    refine ⟨u, IsIntegralClosure.algebraMap_injective C B Q ?_⟩
    change g (algebraMap B C u) = g (d • x)
    change algebraMap B Q u = algebraMap R B d • g x at hu
    rw [Algebra.smul_def] at hu
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R B C, map_mul]
    exact (IsScalarTower.algebraMap_apply B C Q _).symm.trans
      (hu.trans (congrArg (fun z => z * g x) (IsScalarTower.algebraMap_apply B C Q _)))
  · rw [smul_zero]
    exact M.zero_mem
  · intro x y _ _ hx hy
    rw [smul_add]
    exact M.add_mem hx hy
  · intro a x _ hx
    rw [smul_comm d a]
    exact M.smul_mem a hx

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
