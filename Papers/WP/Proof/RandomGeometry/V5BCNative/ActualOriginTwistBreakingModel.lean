import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginContactDeterminantReadout
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer
import Mathlib.Algebra.Polynomial.Roots

/-! A single genuinely moving fourth origin site under a separating twist has an explicit
nonzero contact defect. The other three exact original site frames stay fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Polynomial
open scoped MatrixGroups Polynomial
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicThin

namespace WP.V5.Brownian.BC

set_option maxHeartbeats 1300000 in
-- The leading coefficient is the positive support height at infinity times a nonzero square.
private theorem mixed_scaled_quadratic_nonconstant (a b c u v w y : ℝ)
    (hPos : 0 < a + c) (hw : w ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ actualOriginAffineLowerRow a b c (u + v / s) (w*s + y) ≠ 2 := by
  let A := a-c
  let B := -2*b
  let C₀ := a+c
  let p : ℝ[X] := C (C₀ * w ^ 2) * Polynomial.X^4 +
    C (B * u * w + 2 * C₀ * w * y) * Polynomial.X^3 +
    C (A * u ^ 2 + B * (u * y + v * w) + C₀ * y ^ 2 - 2) * Polynomial.X^2 +
    C (2 * A * u * v + B * v * y) * Polynomial.X + C (A * v ^ 2)
  have hc : p.coeff 4 = C₀*w^2 := by
    simp only [p,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    norm_num
  have hp : p ≠ 0 := by
    intro he
    rw [he,coeff_zero] at hc
    exact (mul_ne_zero hPos.ne' (pow_ne_zero _ hw)) hc.symm
  obtain ⟨r,hr⟩ := (finite_setOfPred_isRoot hp).bddAbove
  let s := max 0 r + 1
  have hs : 0 < s := by dsimp only [s]; linarith only [le_max_left (0 : ℝ) r]
  have hrs : r < s := by dsimp only [s]; linarith only [le_max_right (0 : ℝ) r]
  refine ⟨s,hs,fun he => ?_⟩
  have hFormula : p.eval s =
      s^2 * (actualOriginAffineLowerRow a b c (u + v / s) (w*s + y) - 2) := by
    simp only [p,eval_add,eval_mul,eval_C,eval_pow,eval_X,actualOriginAffineLowerRow,A,B,C₀]
    field_simp [hs.ne']
    ring
  have hEval : p.IsRoot s := by rw [IsRoot,hFormula,he,sub_self,mul_zero]
  exact hrs.not_ge (hr hEval)

/-- The original relative lower row under a literal axial conjugation. -/
theorem axial_conjugation_relative_row (Q B : SL(2, ℝ)) (t : ℝ) :
    let V := Q⁻¹ * diagonal t * B * (diagonal t)⁻¹
    let s := Real.exp t
    V 1 0 = Q⁻¹ 1 0 * B 0 0 + (Q⁻¹ 1 1 * B 1 0) / s ∧
      V 1 1 = (Q⁻¹ 1 0 * B 0 1) * s + Q⁻¹ 1 1 * B 1 1 := by
  intro V s
  have hs : Real.exp (t / 2) * Real.exp (t / 2) = s := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₀ : (diagonal t) 0 0 = Real.exp (t / 2) := rfl
  have h₁ : (diagonal t) 1 1 = (Real.exp (t / 2))⁻¹ := rfl
  have h₀' : (diagonal t)⁻¹ 0 0 = (Real.exp (t / 2))⁻¹ := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact h₁
  have h₁' : (diagonal t)⁻¹ 1 1 = Real.exp (t / 2) := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact h₀
  have hz₀ : (diagonal t) 0 1 = 0 := rfl
  have hz₁ : (diagonal t) 1 0 = 0 := rfl
  have hz₀' : (diagonal t)⁻¹ 0 1 = 0 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl,hz₀]
  have hz₁' : (diagonal t)⁻¹ 1 0 = 0 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl,hz₁]
  constructor <;> dsimp only [V]
  · simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      h₀,h₁,h₀',hz₀,hz₁,hz₁',mul_zero,zero_add,add_zero]
    rw [←hs]
    field_simp [Real.exp_ne_zero]
  · simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      h₀,h₁,h₁',hz₀,hz₁,hz₀',mul_zero,zero_add,add_zero]
    rw [←hs]
    field_simp [Real.exp_ne_zero]

/-- If the other three original contacts stay fixed, axial conjugation of the fourth
foreign chamber word breaks any actual positive contact with that fourth site. -/
theorem actual_origin_separating_twist_fourth_contact_breaks
    (M : Fin 3 → SL(2, ℝ)) (Q B : SL(2, ℝ)) (a b c : ℝ)
    (hMin : (M 0 1 0 * M 1 1 1 - M 0 1 1 * M 1 1 0) *
      (M 0 1 0 * M 2 1 1 - M 0 1 1 * M 2 1 0) * (M 1 1 0 * M 2 1 1 - M 1 1 1 * M 2 1 0) ≠ 0)
    (hPos : 0 < a + c) (hMove : Q⁻¹ 1 0 * B 0 1 ≠ 0)
    (hContact : ∀ i, originKleinDecoration (M i) =
      a + b * (originKleinPole (M i)).re + c * (originKleinPole (M i)).im) :
    ∃ t : ℝ, actualOriginFourContactDefect
      (Fin.snoc M (Q⁻¹ * diagonal t * B * (diagonal t)⁻¹)) ≠ 0 := by
  obtain ⟨s,hs,hsDef⟩ := mixed_scaled_quadratic_nonconstant a b c
    (Q⁻¹ 1 0 * B 0 0) (Q⁻¹ 1 1 * B 1 0) (Q⁻¹ 1 0 * B 0 1) (Q⁻¹ 1 1 * B 1 1) hPos hMove
  let t := Real.log s
  let V := Q⁻¹ * diagonal t * B * (diagonal t)⁻¹
  have hsEq : Real.exp t = s := Real.exp_log hs
  have hR : actualOriginAffineLowerRow a b c (V 1 0) (V 1 1) ≠ 2 := by
    obtain ⟨h0,h1⟩ := axial_conjugation_relative_row Q B t
    change V 1 0 = _ at h0
    change V 1 1 = _ at h1
    rwa [h0,h1,hsEq]
  refine ⟨t,?_⟩
  have hD := actual_origin_four_contact_defect_eq_fourth_residual (Fin.snoc M V) a b c
    (fun i => by simpa only [Fin.snoc_castSucc] using hContact i)
  simp only [Fin.snoc_castSucc,Fin.snoc_last] at hD
  change actualOriginFourContactDefect (Fin.snoc M V) ≠ 0
  rw [hD]
  apply mul_ne_zero _ hMin
  intro he
  exact hR (by linarith only [he])

end WP.V5.Brownian.BC
