import Papers.WP.Proof.AlgebraicGeometry.ActualBranchPolynomialDenominator

/-! The polynomial chart is the intersection of its generic fibre and the Gauss ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial IsLocalRing
open scoped nonZeroDivisors

variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K]

attribute [local instance] Polynomial.algebra

section
local notation "𝔭" => Ideal.map (C : V →+* V[X]) (maximalIdeal V)
local notation "O" => Localization.AtPrime (𝔭)

theorem gauss_unit (V : Type) [CommRing V] [IsLocalRing V] (q : V[X]) (h : ∃ j, q.coeff j = 1) :
    IsUnit (algebraMap V[X] (Localization.AtPrime ((maximalIdeal V).map C)) q) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff _ ((maximalIdeal V).map C) _).mpr
  intro hq
  obtain ⟨i, hi⟩ := h
  have hn := Ideal.mem_map_C_iff.mp hq i
  rw [hi] at hn
  exact (notMem_maximalIdeal.mpr isUnit_one) hn

theorem gauss_intersection {F : Type} [Field F] [Algebra V[X] F] [Algebra K[X] F]
    [Algebra (O) F] [IsScalarTower V[X] K[X] F] [IsScalarTower V[X] (O) F]
    [IsFractionRing (O) F] (b : F)
    (h : b ∈ Set.range (algebraMap K[X] F)) (h' : b ∈ Set.range (algebraMap (O) F)) :
    b ∈ Set.range (algebraMap V[X] F) := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨z, hz⟩ := h'
  by_contra hn
  have hnp : p ∉ Set.range (algebraMap V[X] K[X]) := by
    rintro ⟨a, rfl⟩
    exact hn ⟨a, IsScalarTower.algebraMap_apply V[X] K[X] F a⟩
  obtain ⟨d, q, hd, hu, he⟩ := primitive_polynomial_denominator p hnp
  have hq : algebraMap V[X] (O) q = algebraMap V[X] (O) (C d) * z := by
    apply IsFractionRing.injective (O) F
    rw [map_mul, hz, ← IsScalarTower.algebraMap_apply V[X] (O) F,
      ← IsScalarTower.algebraMap_apply V[X] (O) F, IsScalarTower.algebraMap_apply V[X] K[X] F q,
      he, map_mul, ← IsScalarTower.algebraMap_apply V[X] K[X] F]
  have hi := gauss_unit V q hu
  rw [hq] at hi
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hi
  rw [mul_assoc] at hw
  have hm := (IsLocalization.AtPrime.isUnit_to_map_iff _ (𝔭) _).mp
    (IsUnit.of_mul_eq_one _ hw)
  exact hm (Ideal.mem_map_of_mem _ hd)
end

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
