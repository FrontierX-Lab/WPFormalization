import Papers.WP.Proof.AlgebraicGeometry.ActualBranchRelativeSections

/-! Apply relative finiteness in the original generic section square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {A T B : CommRingCat.{0}}

theorem relative_square [IsDomain A] [IsDomain T] [IsNoetherianRing T] [_root_.IsReduced B]
    (e : CommRingCat.of R ⟶ A) (v : A ⟶ T) (f : T ⟶ B)
    (hA : FiniteNormalization A) (he : e.hom.Flat) (he' : e.hom.FiniteType)
    (h : letI := v.hom.toAlgebra; IsLocalization (R⁰.map e.hom) T)
    (hf : f.hom.Finite) (hfl : f.hom.Flat) :
    letI := (v ≫ f).hom.toAlgebra
    Module.Finite A (integralClosure A B) := by
  let _ := e.hom.toAlgebra
  let _ := v.hom.toAlgebra
  let _ := f.hom.toAlgebra
  let _ := (v ≫ f).hom.toAlgebra
  let : IsScalarTower A T B := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Flat R A := he
  let : Algebra.FiniteType R A := he'
  let : Module.Finite T B := hf
  let : Module.Flat T B := hfl
  let M := R⁰.map e.hom
  let : IsLocalization M T := h
  have hm : M ≤ nonZeroDivisors A := by
    intro m hm
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun hm' =>
      (IsLocalization.map_units T (⟨m, hm⟩ : M)).ne_zero (by
        change algebraMap A T m = 0
        rw [hm', map_zero])
  apply relative_finite (V := R) (D := T) hA M hm
  intro a ha
  exact (IsLocalization.map_units T (⟨e a, a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩ : M)).map
    (algebraMap T B)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
