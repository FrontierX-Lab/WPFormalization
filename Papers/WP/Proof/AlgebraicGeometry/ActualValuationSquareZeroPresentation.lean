import Papers.WP.Proof.AlgebraicGeometry.ActualValuationFinitePresentation

/-! Square-zero algebras of finite torsion-free modules over a valuation base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open MulOpposite

theorem square_finite (A M : Type) [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] : Module.Finite A (TrivSqZeroExt A M) :=
  inferInstanceAs (Module.Finite A (A × M))

theorem square_presentation (V A M : Type) [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [AddCommGroup M] [Module A M] [Module V M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
    [IsScalarTower V A M] [IsScalarTower V Aᵐᵒᵖ M]
    [Module.Finite A M] [Module.IsTorsionFree V M] :
    Algebra.FinitePresentation V (TrivSqZeroExt A M) := by
  let : Module.IsTorsionFree V (TrivSqZeroExt A M) :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr (fun a x h => by
      by_cases ha : a = 0
      · exact Or.inl ha
      have h₁ : a • x.fst = 0 := congrArg TrivSqZeroExt.fst h
      have h₂ : a • x.snd = 0 := congrArg TrivSqZeroExt.snd h
      exact Or.inr (TrivSqZeroExt.ext ((smul_eq_zero.mp h₁).resolve_left ha)
        ((smul_eq_zero.mp h₂).resolve_left ha)))
  let : Module.Finite A (TrivSqZeroExt A M) := square_finite A M
  let : IsScalarTower V A (TrivSqZeroExt A M) := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.FiniteType V (TrivSqZeroExt A M) :=
    Algebra.FiniteType.trans (S := A) inferInstance (Module.Finite.finiteType _)
  exact valuation_finite_presentation V _

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
