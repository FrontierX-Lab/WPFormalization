import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDegreeGeneric

/-! A uniform bound for every evaluation of the model's section ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open Polynomial

variable {A T D B : CommRingCat.{0}}

theorem degree_square [IsDomain A] [IsIntegrallyClosed A] [Nontrivial T]
    (v : A ⟶ T) (f : T ⟶ B) (j : A ⟶ D) (i : D ⟶ B) (he : v ≫ f = j ≫ i)
    (M : Submonoid A) (h : letI := v.hom.toAlgebra; IsLocalization M T)
    (hf : f.hom.Finite) (hfl : f.hom.Flat)
    (hi : Function.Injective i) (hj : j.hom.IsIntegral) :
    letI := j.hom.toAlgebra
    ∃ d : ℕ, ∀ x : D, ∃ p : Polynomial A, p.Monic ∧ p.natDegree ≤ d ∧ aeval x p = 0 := by
  let _ := v.hom.toAlgebra
  let _ := j.hom.toAlgebra
  let _ := f.hom.toAlgebra
  let _ := (f.hom.comp v.hom).toAlgebra
  have : IsScalarTower A T B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization M T := h
  have : Module.Finite T B := hf
  have : Module.Flat T B := hfl
  let e : D →ₐ[A] B :=
    { __ := i.hom
      commutes' := fun a => ConcreteCategory.congr_hom he.symm a }
  have hm : M ≤ nonZeroDivisors A := by
    intro m hm
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun hm' =>
      (IsLocalization.map_units T (⟨m, hm⟩ : M)).ne_zero (by
        change algebraMap A T m = 0
        rw [hm', map_zero])
  exact uniform_degree (T := T) M hm e hi hj


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
