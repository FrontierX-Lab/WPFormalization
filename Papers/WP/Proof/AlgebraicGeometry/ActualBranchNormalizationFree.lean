import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizationDenominator

/-! The full normalization over any characteristic-zero PID satisfies the lattice hypotheses. -/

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
    [IsPrincipalIdealRing R] [CharZero R] [Module.IsTorsionFree R B] [_root_.IsReduced B]

theorem normalized_line_lattice :
    Module.Finite R C ∧ Module.Free R C ∧ Function.Injective (IsScalarTower.toAlgHom R B C) ∧
      ∃ d : R, d ≠ 0 ∧
        ∀ c : C, d • c ∈ (IsScalarTower.toAlgHom R B C).toLinearMap.range := by
  let Q := FractionRing B
  have : IsScalarTower R C Q := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R B Q, IsScalarTower.algebraMap_apply R B C,
      IsScalarTower.algebraMap_apply B C Q]
  have : Module.Finite R C := line_normalized_finite (B := B) (Q := Q)
  obtain ⟨f, hf, hF⟩ := finite_fraction_action (R := R) (B := B) (Q := Q)
  have : Module.IsTorsionFree R Q := Module.IsTorsionFree.trans (FractionRing R)
  have : Module.IsTorsionFree R C := Module.isTorsionFree_iff_smul_eq_zero.mpr (by
    intro r c he
    let g := IsScalarTower.toAlgHom R C Q
    have hz : r • g c = 0 := (map_smul g r c).symm.trans ((congrArg g he).trans (map_zero g))
    exact (smul_eq_zero.mp hz).imp_right fun h =>
      IsIntegralClosure.algebraMap_injective C B Q (h.trans (map_zero g).symm))
  refine ⟨inferInstance, inferInstance, ?_, normalization_denominator⟩
  intro x y he
  apply IsFractionRing.injective B Q
  rw [IsScalarTower.algebraMap_apply B C Q x, IsScalarTower.algebraMap_apply B C Q y]
  exact congrArg (algebraMap C Q) he

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
