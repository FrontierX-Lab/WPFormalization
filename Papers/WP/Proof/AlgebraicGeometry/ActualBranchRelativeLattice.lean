import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTargetNormalizationBasis

/-! Relative normalization inside a generic algebra, retaining its singularities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {V A B : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [CommRing B] [Algebra A B]

theorem relative_lattice {M N : Type} [CommRing M] [CommRing N] [Algebra A M] [Algebra A N]
    [Module.Finite A M] [Module.IsTorsionFree A N]
    (hv : ∀ a : V, a ≠ 0 → IsUnit (algebraMap A B (algebraMap V A a)))
    (f : B →ₐ[A] N) (g : M →ₐ[A] N) (hf : Function.Injective f) (hg : Function.Injective g)
    (hl : ∀ x : B, _root_.IsIntegral A x → f x ∈ Set.range g) :
    Module.Finite A (integralClosure A B) := by
  let : Algebra V M := ((algebraMap A M).comp (algebraMap V A)).toAlgebra
  let : Algebra V N := ((algebraMap A N).comp (algebraMap V A)).toAlgebra
  let : Algebra V B := ((algebraMap A B).comp (algebraMap V A)).toAlgebra
  let : IsScalarTower V A M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower V A N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower V A B := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.IsTorsionFree V N := Module.IsTorsionFree.trans A
  let : Module.IsTorsionFree V M := Module.isTorsionFree_iff_smul_eq_zero.mpr (by
    intro a x h
    by_cases ha : a = 0
    · exact Or.inl ha
    have he : a • g x = 0 :=
      ((g.toLinearMap.restrictScalars V).map_smul a x).symm.trans
        ((congrArg g h).trans (map_zero g))
    exact Or.inr (hg (((smul_eq_zero.mp he).resolve_left ha).trans (map_zero g).symm)))
  change Module.Finite A (integralClosure A B).toSubmodule
  apply Module.Finite.iff_fg.mpr
  apply lattice_intersection V g.toLinearMap f.toLinearMap hf
  · intro a ha x
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp (hv a ha)
    refine ⟨c * x, ?_⟩
    change a • (c * x) = x
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply V A B, ← mul_assoc, hc, one_mul]
  intro x
  refine ⟨hl x, ?_⟩
  rintro ⟨y, hy⟩
  change g y = f x at hy
  have h : _root_.IsIntegral A (g y) := (Algebra.IsIntegral.isIntegral y).map g
  rw [hy] at h
  obtain ⟨p, hp, he⟩ := h
  refine ⟨p, hp, hf ?_⟩
  change f (Polynomial.aeval x p) = f 0
  rw [map_zero, ← Polynomial.aeval_algHom_apply]
  exact he

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
