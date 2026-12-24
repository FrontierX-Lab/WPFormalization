import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSharedDecoration

/-! A compatible physical cusp rescaling cancels the common null factor
from every adjacent triangle's original logarithmic side ratios. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- Physical edge determinants are symmetric in their two actual cusps. -/
theorem actual_origin_physical_lambda_comm (A B : SL(2, ℝ)) :
    actualOriginPhysicalLambda A B = actualOriginPhysicalLambda B A := by
  unfold actualOriginPhysicalLambda
  rw [show B 1 0*A 1 1-B 1 1*A 1 0 = -(A 1 0*B 1 1-A 1 1*B 1 0) by ring,abs_neg]

/-- A pair of distinct true cusps has strictly positive physical lambda. -/
theorem actual_origin_physical_lambda_pos (A B : SL(2, ℝ))
    (h : originKleinPole A ≠ originKleinPole B) :
    0 < actualOriginPhysicalLambda A B :=
  abs_pos.mpr (actual_origin_nonzero_lower_row_minor_of_distinct_poles A B h)

/-- Rescaling a genuine lower row multiplies its two-cusp physical lambda
by the positive amount, before any common physical frame change. -/
theorem actual_origin_physical_lambda_left_scale (A B : SL(2, ℝ)) (s : ℝ) (hs : 0 < s) :
    actualOriginPhysicalLambda (actualOriginDecorationScaleSL s hs.ne' * A) B =
      s * actualOriginPhysicalLambda A B := by
  unfold actualOriginPhysicalLambda
  have h (j : Fin 2) : (actualOriginDecorationScaleSL s hs.ne' * A) 1 j = s * A 1 j := by
    simp [actualOriginDecorationScaleSL,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two]
  rw [h,h,show s*A 1 0*B 1 1-s*A 1 1*B 1 0 = s*(A 1 0*B 1 1-A 1 1*B 1 0) by ring,
    abs_mul,abs_of_pos hs]

/-- The actual four-corner shear splits into oriented log ratios of the
original two pairs of sides, with the common side decorations cancelling. -/
theorem actual_origin_physical_shear_eq_two_log_ratios (A B C D : SL(2, ℝ))
    (hAC : originKleinPole A ≠ originKleinPole C) (hBC : originKleinPole B ≠ originKleinPole C)
    (hBD : originKleinPole B ≠ originKleinPole D) (hAD : originKleinPole A ≠ originKleinPole D) :
    actualOriginPhysicalShear A B C D =
      Real.log (actualOriginPhysicalLambda A C / actualOriginPhysicalLambda B C) +
      Real.log (actualOriginPhysicalLambda B D / actualOriginPhysicalLambda A D) := by
  let x := actualOriginPhysicalLambda A C
  let y := actualOriginPhysicalLambda B C
  let u := actualOriginPhysicalLambda B D
  let v := actualOriginPhysicalLambda A D
  have hx := actual_origin_physical_lambda_pos A C hAC
  have hy := actual_origin_physical_lambda_pos B C hBC
  have hu := actual_origin_physical_lambda_pos B D hBD
  have hv := actual_origin_physical_lambda_pos A D hAD
  change Real.log (x*u/(y*v)) = Real.log (x/y)+Real.log (u/v)
  rw [Real.log_mul (div_ne_zero hx.ne' hy.ne') (div_ne_zero hu.ne' hv.ne') |>.symm]
  congr 1
  exact div_mul_div_comm x y u v |>.symm

/-- Normalizing one retained apex decoration makes both of its true spokes
carry the same factor as the base. The normalized base is its actual width. -/
theorem actual_origin_normalized_null_triangle_physical_lambdas
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (r a b : ℝ)
    (hr : 0 < r) (hab : a < b)
    (ha : a ∈ actualOriginNullContactAbscissas Γ P Q r)
    (hb : b ∈ actualOriginNullContactAbscissas Γ P Q r) :
    let M (g : Γ) := P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ))
    let D := 2 / (r * originKleinDecoration Q⁻¹)
    ∃ (g h : Γ) (hD : 0 < D),
      let A := actualOriginDecorationScaleSL (Real.sqrt D) (Real.sqrt_pos.mpr hD).ne' * Q⁻¹
      a = -((M g * Q) 1 1 / (M g * Q) 1 0) ∧
      b = -((M h * Q) 1 1 / (M h * Q) 1 0) ∧
      actualOriginPhysicalLambda (M g) (M h) = D * (b-a) ∧
      actualOriginPhysicalLambda (M g) A = D ∧ actualOriginPhysicalLambda (M h) A = D := by
  intro M D
  obtain ⟨g,h,hg,hh,hBase,hgA,hhA⟩ := actual_origin_null_contact_physical_lambda Γ P Q p
    hp hP r a b hr hab ha hb
  have hD : 0 < D := div_pos (by norm_num) (mul_pos hr (originKleinDecoration_pos _))
  let s := Real.sqrt D
  have hs : 0 < s := Real.sqrt_pos.mpr hD
  refine ⟨g,h,hD,hg,hh,hBase,?_,?_⟩
  · rw [actual_origin_physical_lambda_comm (M g),actual_origin_physical_lambda_left_scale _ _ s hs,
      actual_origin_physical_lambda_comm Q⁻¹,hgA,Real.mul_self_sqrt hD.le]
  · rw [actual_origin_physical_lambda_comm (M h),actual_origin_physical_lambda_left_scale _ _ s hs,
      actual_origin_physical_lambda_comm Q⁻¹,hhA,Real.mul_self_sqrt hD.le]

end WP.V5.Brownian.BC
