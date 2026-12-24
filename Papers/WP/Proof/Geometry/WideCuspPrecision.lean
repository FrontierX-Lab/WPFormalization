import Papers.WP.Proof.Geometry.UnitParabolicPrecision
import Papers.WP.Proof.Geometry.ParabolicFrame

/-! Torsion-free strength of cusp separation. The trace of the product of
two signed unit parabolics excludes lower-left entries between zero and two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups

/-- At two unit primitive cusp frames, a deck comparison either preserves
the ideal point or has lower-left entry of modulus at least two. -/
theorem framed_unit_parabolic_lower_left_two (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (P Q : SL(2, ℝ)) (γ δ a : Γ)
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (hQ : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1) :
    (Q⁻¹ * (a : SL(2, ℝ)) * P) 1 0 = 0 ∨
      2 ≤ |(Q⁻¹ * (a : SL(2, ℝ)) * P) 1 0| := by
  let M := Q⁻¹ * (a : SL(2, ℝ)) * P
  let A := inFrame P γ
  let B := inFrame Q δ
  let C := M * A * M⁻¹
  let b : Γ := a * γ * a⁻¹
  have hC : inFrame Q b = C := by
    simp only [b, M, inFrame, Subgroup.coe_mul, Subgroup.coe_inv, C, A]
    group
  have hBC : inFrame Q ((δ * b : Γ) : SL(2, ℝ)) = B * C := by
    rw [← hC]
    simp only [B, Subgroup.coe_mul, inFrame]
    group
  obtain ⟨hσ, ha01, ha10, ha11⟩ := signed_unit_entries A hP
  obtain ⟨hτ, hb01, hb10, hb11⟩ := signed_unit_entries B hQ
  obtain ⟨hc00, _, hc10, hc11⟩ :=
    signed_unit_conjugate_entries A M (A 0 0) rfl ha01 ha10 ha11
  change C 0 0 = _ at hc00
  change C 1 0 = _ at hc10
  change C 1 1 = _ at hc11
  have hTrace : Matrix.trace (B * C).val = B 0 0 * A 0 0 * (2 - (M 1 0) ^ 2) := by
    change Matrix.trace (B.val * C.val) = _
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hb01, hb10, hb11,
      zero_mul, zero_add, hc00, hc10, hc11]
    ring
  have h := FreeLoops.abs_trace_ge_two Γ (δ * b)
  rw [← trace_inFrame Q, hBC, hTrace, abs_mul, abs_mul, hσ, hτ, one_mul, one_mul] at h
  by_contra! hbad
  obtain ⟨hne, hlt⟩ := hbad
  have hsq₀ : 0 < (M 1 0) ^ 2 := sq_pos_of_ne_zero hne
  have hsq₁ : (M 1 0) ^ 2 < 4 := by
    have hp := pow_lt_pow_left₀ hlt (abs_nonneg (M 1 0)) (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hp
  exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith, by linarith⟩)

end WP.Geometry.HyperbolicCusps
