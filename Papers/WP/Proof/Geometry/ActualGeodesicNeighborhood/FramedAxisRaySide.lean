import Papers.WP.Proof.Geometry.ClosedDiskKleinOrientation
import Papers.WP.Proof.Geometry.KleinVerticalSideTails

/-! The same written signed side of an actual directed primitive lift
has the same Klein determinant at every genuine point of that lift. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

/-- In the positive original axial direction, the physical left and
right shores are exactly the signs of the Klein determinant. -/
theorem actual_framed_axis_orientation_sign (P : SL(2, ℝ)) (s t : ℝ) (hst : s < t) (z : ℍ) :
    let v := orient (klein (conjugateAxis P s)) (klein (conjugateAxis P t)) (klein z)
    (0 < v ↔ (P⁻¹ • z).re < 0) ∧ (v < 0 ↔ 0 < (P⁻¹ • z).re) := by
  let A := Matrix.SpecialLinearGroup.mapGL ℝ P
  let w := P⁻¹ • z
  have hA (x : ℍ) : kleinAction A (klein x) = klein (P • x) := kleinAction_klein A x
  have hd : A.val.det = 1 := by simp [A]
  have hs := kleinAction_orient_sign_closed A (klein (axis s)) (klein (axis t)) (klein w)
    (klein_norm_lt_one _).le (klein_norm_lt_one _).le (klein_norm_lt_one _).le
  simp only [hA,show P • w = z from smul_inv_smul P z,hd,one_pow,one_mul] at hs
  have hIm : (klein (axis s)).im < (klein (axis t)).im := by
    by_contra! h
    have hh := (WP.Geometry.RetainedSides.klein_im_le_iff_of_re_eq (axis t) (axis s)
      (by simp)).mp h
    exact (Real.exp_lt_exp.mpr hst).not_ge hh
  have hRe (x : ℝ) : (klein (axis x)).re = 0 := by simp [klein]
  let D := (klein (axis t)).im - (klein (axis s)).im
  have hD : 0 < D := sub_pos.mpr hIm
  have hRead : orient (klein (axis s)) (klein (axis t)) (klein w) = -D * (klein w).re := by
    simp only [orient,cross,Complex.sub_re,Complex.sub_im,hRe,sub_self,sub_zero,zero_mul,
      zero_sub,D,neg_mul]
  have hNeg : 0 < -D * (klein w).re ↔ w.re < 0 := by
    rw [neg_mul,neg_pos,show D * (klein w).re = (klein w).re * D by ring,
      ← show (0 : ℝ) * D = 0 from zero_mul D, mul_lt_mul_iff_left₀ hD,zero_mul]
    change 2 * w.re / kleinDenom w < 0 ↔ w.re < 0
    rw [div_lt_iff₀ (kleinDenom_pos w),zero_mul]
    constructor <;> intro h <;> linarith
  have hPos : -D * (klein w).re < 0 ↔ 0 < w.re := by
    rw [neg_mul,neg_lt_zero,show D * (klein w).re = (klein w).re * D by ring,
      ← show (0 : ℝ) * D = 0 from zero_mul D, mul_lt_mul_iff_left₀ hD,zero_mul]
    change 0 < 2 * w.re / kleinDenom w ↔ 0 < w.re
    rw [lt_div_iff₀ (kleinDenom_pos w),zero_mul]
    constructor <;> intro h <;> linarith
  rw [hRead] at hs
  exact ⟨hs.1.trans hNeg,hs.2.trans hPos⟩

end WP.V5.Stage1.GeodesicNeighborhood
