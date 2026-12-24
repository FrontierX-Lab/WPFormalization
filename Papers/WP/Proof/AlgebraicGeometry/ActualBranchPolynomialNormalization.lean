import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGaussProlongation

/-! The affine line over a complex valuation ring with algebraically closed fraction
field has finite normalization in every finite extension of its function field. -/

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

local notation "𝔭" => Ideal.map (C : V →+* V[X]) (maximalIdeal V)
local notation "O" => Localization.AtPrime (𝔭)

variable [Algebra ℂ V] [IsAlgClosed K]

include K

set_option maxHeartbeats 1900000 in
-- The two localizations of the polynomial ring lie in the same fraction field.
theorem polynomial_normalization (F L : Type) [Field F] [Field L] [Algebra V[X] F]
    [IsFractionRing V[X] F] [Algebra V[X] L] [Algebra F L] [IsScalarTower V[X] F L]
    [FiniteDimensional F L] : Module.Finite V[X] (integralClosure V[X] L) := by
  let : Algebra V F := ((algebraMap V[X] F).comp C).toAlgebra
  let : IsScalarTower V V[X] F := IsScalarTower.of_algebraMap_eq' rfl
  have hin : Function.Injective (algebraMap V F) :=
    (IsFractionRing.injective V[X] F).comp Polynomial.C_injective
  let : Algebra K F := (IsFractionRing.lift (K := K) hin).toAlgebra
  let : IsScalarTower V K F :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsFractionRing.lift_algebraMap hin x).symm)
  let : Module.IsTorsionFree V F := Module.isTorsionFree_iff_smul_eq_zero.mpr (by
    intro r x h
    rwa [Algebra.smul_def, mul_eq_zero, map_eq_zero_iff _ hin] at h)
  let S := V⁰.map (C : V →+* V[X])
  have hS : S ≤ (V[X])⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (by simpa using nonZeroDivisors.ne_zero ha)
  let : IsLocalization S K[X] := Polynomial.isLocalization V⁰ K
  obtain ⟨aU, htU, hfU⟩ := localization_fraction S hS K[X] F
  obtain ⟨aC, htC, hfC⟩ := localization_fraction (𝔭).primeCompl
    (𝔭).primeCompl_le_nonZeroDivisors (O) F
  let : Algebra ℂ (O) := ((algebraMap V (O)).comp (algebraMap ℂ V)).toAlgebra
  obtain ⟨hV, hs⟩ := gauss_valuation (K := K) (V := V) F
  have hu (v : V) (hv : v ≠ 0) : IsUnit (algebraMap V[X] K[X] (algebraMap V V[X] v)) :=
    IsLocalization.map_units K[X] (⟨C v, v, mem_nonZeroDivisors_of_ne_zero hv, rfl⟩ : S)
  exact normalization_intersection (𝔭).primeCompl hu (algebraMap K F) hs
    (gauss_intersection (K := K) (V := V)) L

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
