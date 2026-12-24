import Papers.WP.Proof.Geometry.SemiIdealGeodesics
import Papers.WP.Proof.Geometry.UnitCuspGeometry

/-! The two true vertical normals at a maximal width-one cusp contact,
with their exact height inversion and distinct longitudinal phases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicModel.Axial.AxisClassification HyperbolicMargulis
open WP.Geometry.HyperbolicGaussBonnet

/-- Literal point on the vertical line at real coordinate (x). -/
def cuspNormalPoint (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x,y⟩,hy⟩

/-- The original matrix maps the vertical line above its pole to the
vertical line above its image of infinity and reverses the height. -/
theorem cusp_nonupper_matrix_vertical_normal
    (A : SL(2, ℝ)) (hc : A 1 0 ≠ 0) (y : ℝ) (hy : 0 < y) :
    A • cuspNormalPoint (-(A 1 1 / A 1 0)) y hy =
      cuspNormalPoint (A 0 0 / A 1 0) (1 / ((A 1 0)^2*y))
        (one_div_pos.mpr (mul_pos (sq_pos_of_ne_zero hc) hy)) := by
  let z := cuspNormalPoint (-(A 1 1 / A 1 0)) y hy
  have hReal : A 1 0 * z.re + A 1 1 = 0 := by
    change A 1 0 * -(A 1 1 / A 1 0) + A 1 1 = 0
    field_simp
    ring
  have hm : z.im = y := rfl
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (A • z).re = A 0 0 / A 1 0
    rw [specialLinear_smul_re,hReal,hm,mul_zero,zero_add,zero_pow (by norm_num : 2 ≠ 0),
      zero_add,mul_pow]
    field_simp [hy.ne']
  · let g := Matrix.SpecialLinearGroup.mapGL ℝ A
    change (g • z).im = 1 / ((A 1 0)^2*y)
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change |A.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom g z) = _
    rw [A.property,abs_one,one_mul]
    have hDen : Complex.normSq (UpperHalfPlane.denom g z) =
        (A 1 0 * z.re + A 1 1)^2 + (A 1 0 * z.im)^2 := by
      change Complex.normSq ((A 1 0 : ℂ) * (z : ℂ) + A 1 1) = _
      simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
    rw [hDen,hReal,hm,zero_pow (by norm_num : 2 ≠ 0),zero_add,mul_pow]
    field_simp [hy.ne']

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

/-- The two real coordinates of a true contact of a unit cusp are distinct
modulo its original signed integer period. Equality would fix the actual
positive-height point by a nontrivial deck motion. -/
theorem cusp_tangency_normal_phases_distinct
    (P M : Γ) (hP : (P : SL(2, ℝ)) = unipotent 1 ∨
      (P : SL(2, ℝ)) = -unipotent 1)
    (hc : (M : SL(2, ℝ)) 1 0 ≠ 0) (n : ℤ) :
    (M : SL(2, ℝ)) 0 0 / (M : SL(2, ℝ)) 1 0 ≠
      -((M : SL(2, ℝ)) 1 1 / (M : SL(2, ℝ)) 1 0) + (n : ℝ) := by
  intro hPhase
  let A : SL(2, ℝ) := M
  let c := A 1 0
  let y := 1 / |c|
  have hY : 0 < y := one_div_pos.mpr (abs_pos.mpr hc)
  let x := -(A 1 1 / c)
  let z := cuspNormalPoint x y hY
  have hP' : inFrame (1 : SL(2, ℝ)) P = unipotent 1 ∨
      inFrame (1 : SL(2, ℝ)) P = -unipotent 1 := by simpa [inFrame] using hP
  have hShift (w : ℍ) : ((P : SL(2, ℝ)) ^ n) • w = (n : ℝ) +ᵥ w := by
    simpa only [one_smul,mul_one] using framed_parabolic_zpow (1 : SL(2, ℝ)) P 1 hP' n w
  have hMY (v : ℝ) (hv : 0 < v) :
      (A • cuspNormalPoint x v hv).im = 1 / (c^2*v) := by
    rw [cusp_nonupper_matrix_vertical_normal A hc v hv]
    rfl
  have hDen : c^2*y = |c| := by
    dsimp only [y]
    rw [← sq_abs c]
    field_simp [abs_ne_zero.mpr hc]
  have hMY₀ : (A • z).im = y := by rw [hMY y hY,hDen]
  have hZ : (M : SL(2, ℝ)) • z = ((P : SL(2, ℝ)) ^ n) • z := by
    rw [hShift]
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (A • z).re = ((n : ℝ) +ᵥ z).re
      rw [UpperHalfPlane.vadd_re,show (A • z).re = A 0 0 / c from
        congrArg UpperHalfPlane.re (cusp_nonupper_matrix_vertical_normal A hc y hY)]
      exact hPhase.trans (add_comm _ _)
    · change (A • z).im = ((n : ℝ) +ᵥ z).im
      rw [hMY₀,UpperHalfPlane.vadd_im]
      rfl
  have hEq : M = P ^ n := IsCancelSMul.right_cancel _ _ z (by
    change (M : SL(2, ℝ)) • z = ((P ^ n : Γ) : SL(2, ℝ)) • z
    rwa [Subgroup.coe_zpow])
  let w := cuspNormalPoint x (2*y) (mul_pos (by norm_num) hY)
  have hToo : (A • w).im = 2*y := by
    change ((M : SL(2, ℝ)) • w).im = _
    rw [hEq,Subgroup.coe_zpow,hShift,UpperHalfPlane.vadd_im]
    rfl
  rw [hMY (2*y) (mul_pos (by norm_num) hY)] at hToo
  have hYEq : 1 / (c^2*y) = y := (hMY y hY).symm.trans hMY₀
  have hcY : c^2*y ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) hY.ne'
  have hTwice : 1 / (c^2*(2*y)) = (1 / (c^2*y))/2 := by field_simp
  rw [hTwice,hYEq] at hToo
  linarith only [hToo,hY]

end WP.Geometry.HyperbolicCusps
