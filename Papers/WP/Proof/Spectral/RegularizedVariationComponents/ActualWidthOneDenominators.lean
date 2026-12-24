import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive
import Papers.WP.Proof.Geometry.WideCuspPrecision
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The lower-left denominators in the original width-one scattering
matrix, before grouping the terms of its determinant series. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount

open WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving WP.V5.Stage1.CuspFourier

/-- Every nonzero width-one double-coset denominator has modulus at
least two on the original torsion-free surface. -/
theorem actual_width_one_entry_denominator_ge_two
    (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (i j : Fin C.count) (a : Γ)
    (ha : ((C.scaling i)⁻¹ * (a : SL(2, ℝ)) * C.scaling j) 1 0 ≠ 0) :
    2 ≤ |((C.scaling i)⁻¹ * (a : SL(2, ℝ)) * C.scaling j) 1 0| :=
  (framed_unit_parabolic_lower_left_two Γ (C.scaling j) (C.scaling i)
    (C.generator j) (C.generator i) a
    (atlas_generator_signed_frame Γ C j) (atlas_generator_signed_frame Γ C i)).resolve_left ha

/-- All actual determinant denominator products have the uniform
width-one lower bound. Cancellation among terms with equal denominators
can only remove values from this support. -/
theorem actual_width_one_determinant_denominator_ge
    (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (σ : Equiv.Perm (Fin C.count)) (a : Fin C.count → Γ)
    (ha : ∀ i, ((C.scaling i)⁻¹ * (a i : SL(2, ℝ)) * C.scaling (σ i)) 1 0 ≠ 0) :
    (2 : ℝ) ^ C.count ≤
      ∏ i, |((C.scaling i)⁻¹ * (a i : SL(2, ℝ)) * C.scaling (σ i)) 1 0| := by
  have hprod := Finset.prod_le_prod₀
    (s := (Finset.univ : Finset (Fin C.count)))
    (f := fun _ => (2 : ℝ))
    (g := fun i => |((C.scaling i)⁻¹ * (a i : SL(2, ℝ)) * C.scaling (σ i)) 1 0|)
    (fun _ _ => by norm_num)
    (fun i _ => actual_width_one_entry_denominator_ge_two Γ C i (σ i) (a i) (ha i))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod

end WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount
