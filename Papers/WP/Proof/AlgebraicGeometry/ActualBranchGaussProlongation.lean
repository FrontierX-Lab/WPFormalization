import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGaussIntersection

/-! The Gauss localization has divisible value group inherited from the ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors

theorem localization_fraction {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A) (hM : M ≤ A⁰) (B F : Type) [CommRing B] [Algebra A B]
    [IsLocalization M B] [Field F] [Algebra A F] [IsFractionRing A F] :
    ∃ _ : Algebra B F, IsScalarTower A B F ∧ IsFractionRing B F := by
  have h (m : M) : IsUnit (algebraMap A F m.val) :=
    IsLocalization.map_units F (⟨_, hM m.property⟩ : A⁰)
  let f : B →+* F := IsLocalization.lift h
  let : Algebra B F := f.toAlgebra
  let : IsScalarTower A B F :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq h a).symm)
  exact ⟨inferInstance, inferInstance,
    IsFractionRing.isFractionRing_of_isLocalization M B F hM⟩

open Polynomial IsLocalRing

variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K]

attribute [local instance] Polynomial.algebra

local notation "𝔭" => Ideal.map (C : V →+* V[X]) (maximalIdeal V)
local notation "O" => Localization.AtPrime (𝔭)

variable [IsAlgClosed K]

theorem gauss_valuation (F : Type) [Field F] [Algebra V[X] F] [IsFractionRing V[X] F]
    [Algebra V F] [Algebra K F] [IsScalarTower V K F] [IsScalarTower V V[X] F]
    [Algebra (O) F] [IsScalarTower V[X] (O) F] [IsFractionRing (O) F] :
    ValuationRing (O) ∧ ∀ b : F, ∃ (c : K) (u : O), IsUnit u ∧
      algebraMap (O) F u * algebraMap K F c = b := by
  let : IsScalarTower V (O) F := IsScalarTower.of_algebraMap_eq (fun v => by
    rw [IsScalarTower.algebraMap_apply V V[X] F, IsScalarTower.algebraMap_apply V V[X] (O),
      IsScalarTower.algebraMap_apply V[X] (O) F])
  let : IsIntegrallyClosed (O) :=
    isIntegrallyClosed_of_isLocalization _ (𝔭).primeCompl
      (𝔭).primeCompl_le_nonZeroDivisors
  let : IsIntegrallyClosedIn (O) F := isIntegrallyClosedIn_iff.mpr
    ⟨IsFractionRing.injective _ _, fun h => IsIntegrallyClosed.isIntegral_iff.mp h⟩
  let : Algebra.IsAlgebraic V[X] F := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic F F)
  obtain ⟨_, hv, hf⟩ := actualGaussChart_valuation_of_algebraic V V[X] (O) K F
    (actualGaussChart_factorPolynomial K (gauss_unit V))
  refine ⟨hv, fun b => ?_⟩
  obtain ⟨c, u, hu, he⟩ := hf b
  exact ⟨c, u, hu, (mul_comm _ _).trans he⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
