import Papers.WP.Proof.AlgebraicGeometry.ActualValuationLatticeIntersection

/-! A finite system of integral linear tests implies finite normalization over the base chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {V K A B F ι : Type}
    [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [CommRing B] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Field K] [Algebra V K] [IsFractionRing V K] [Algebra K B] [IsScalarTower V K B]
    [Field F] [Algebra V F] [Algebra A F] [IsScalarTower V A F]
    [Module.IsTorsionFree V F] [Finite ι]

theorem torsion_free_functions (V A ι : Type) [CommRing V] [IsDomain V] [CommRing A]
    [Algebra V A] [Module.IsTorsionFree V A] : Module.IsTorsionFree V (ι → A) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro v f he
  by_cases hv : v = 0
  · exact Or.inl hv
  right
  ext i
  have h : v • f i = 0 := congrFun he i
  exact (smul_eq_zero.mp h).resolve_left hv

include V K in
theorem finite_of_integral_coordinates (f : B →ₗ[A] ι → F) (hf : Function.Injective f)
    (hc : ∀ x, _root_.IsIntegral A x ↔ ∀ i, ∃ a : A, algebraMap A F a = f x i) :
    Module.Finite A (integralClosure A B) := by
  let g : (ι → A) →ₗ[A] ι → F :=
    LinearMap.pi (fun i => (Algebra.linearMap A F).comp (LinearMap.proj i))
  let : Module.IsTorsionFree V (ι → A) := torsion_free_functions V A ι
  let : Module.IsTorsionFree V (ι → F) := torsion_free_functions V F ι
  change Module.Finite A (integralClosure A B).toSubmodule
  apply Module.Finite.iff_fg.mpr
  apply lattice_intersection V g f hf
  · intro a ha x
    have hn := mt ((map_eq_zero_iff _ (IsFractionRing.injective V K)).mp) ha
    refine ⟨(algebraMap V K a)⁻¹ • x, ?_⟩
    change a • ((algebraMap V K a)⁻¹ • x) = x
    rw [← IsScalarTower.algebraMap_smul K a, smul_inv_smul₀ hn]
  · intro x
    change _root_.IsIntegral A x ↔ _
    rw [hc]
    constructor
    · intro h
      choose a ha using h
      exact ⟨a, funext ha⟩
    · rintro ⟨a, ha⟩ i
      exact ⟨a i, congrFun ha i⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
