import Papers.WP.Proof.Geometry.TwoIdealTriangleRegion
import Papers.WP.Proof.Geometry.HyperbolicMeasure

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise
open Set MeasureTheory InnerProductGeometry

namespace WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel

/-- The finite interior angle uses the actual upward vertical tangent and
actual circle derivative toward 0, with the original Poincare scaling at p. -/
def zeroInfinityInteriorAngle (p : ℍ) : ℝ :=
  angle ((1 / p.im) • Complex.I) ((1 / p.im) •
    deriv (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p)) (zeroInfinityAngle p))

/-- The actual upward vertical boundary curve through p, at parameter zero. -/
def zeroInfinityVerticalCurve (p : ℍ) (t : ℝ) : ℂ := ⟨p.re, p.im * Real.exp t⟩

theorem zeroInfinityVerticalCurve_zero (p : ℍ) : zeroInfinityVerticalCurve p 0 = (p : ℂ) := by
  apply Complex.ext <;> simp [zeroInfinityVerticalCurve]

theorem zeroInfinityVerticalCurve_im_pos (p : ℍ) (t : ℝ) :
    0 < (zeroInfinityVerticalCurve p t).im := mul_pos p.im_pos (Real.exp_pos t)

theorem hasDerivAt_zeroInfinityVerticalCurve (p : ℍ) (t : ℝ) :
    HasDerivAt (zeroInfinityVerticalCurve p) ((p.im * Real.exp t) • Complex.I) t := by
  have h := ((((Real.hasDerivAt_exp t).const_mul p.im).ofReal_comp).mul_const
    Complex.I).const_add (p.re : ℂ)
  convert h using 1
  funext s
  apply Complex.ext <;> simp only [zeroInfinityVerticalCurve, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]

/-- The stated angle is exactly the angle of the two actual boundary derivatives
at their shared finite vertex, with the original Poincare metric scaling. -/
theorem zeroInfinityInteriorAngle_actual_derivatives (p : ℍ) :
    angle ((1 / p.im) • deriv (zeroInfinityVerticalCurve p) 0)
      ((1 / p.im) • deriv (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p))
        (zeroInfinityAngle p)) = zeroInfinityInteriorAngle p := by
  rw [poincare_tangent_angle, (hasDerivAt_zeroInfinityVerticalCurve p 0).deriv,
    Real.exp_zero, mul_one, angle_smul_left_of_pos _ _ p.im_pos]
  exact (poincare_tangent_angle p _ _).symm

theorem zeroInfinityInteriorAngle_eq (p : ℍ) (hp : 0 < p.re) :
    zeroInfinityInteriorAngle p = zeroInfinityAngle p := by
  rw [zeroInfinityInteriorAngle, poincare_tangent_angle,
    (hasDerivAt_circleCurve _ _ _).deriv,
    angle_smul_right_of_pos _ _ (zeroInfinityRadius_pos p hp)]
  exact angle_vertical_circleTangent _ (zeroInfinityAngle_mem p hp).1.le
    (zeroInfinityAngle_mem p hp).2.le

theorem zeroInfinityInteriorAngle_mem (p : ℍ) (hp : 0 < p.re) :
    zeroInfinityInteriorAngle p ∈ Ioo 0 Real.pi := by
  rw [zeroInfinityInteriorAngle_eq p hp]
  exact zeroInfinityAngle_mem p hp

/-- Actual two-ideal triangle area, reusing the already proved endpoint-inclusive
semi-ideal change of variables, with no new area interface or limit assumption. -/
theorem volume_zeroInfinityTriangle (p : ℍ) (hp : 0 < p.re) :
    volume (zeroInfinityTriangle p) = ENNReal.ofReal (Real.pi - zeroInfinityInteriorAngle p) := by
  rw [zeroInfinityTriangle_eq_semiIdealTriangle p hp, zeroInfinityInteriorAngle_eq p hp]
  exact volume_semiIdealTriangle _ _ _ _ (zeroInfinityRadius_pos p hp)
    (zeroInfinityAngle_mem p hp).1.le (zeroInfinityAngle_mem p hp).2.le le_rfl

theorem volume_closedZeroInfinityTriangle (p : ℍ) (hp : 0 < p.re) :
    volume (closedZeroInfinityTriangle p) =
      ENNReal.ofReal (Real.pi - zeroInfinityInteriorAngle p) := by
  rw [measure_congr (closedZeroInfinityTriangle_ae_eq p hp)]
  exact volume_zeroInfinityTriangle p hp

theorem zeroInfinityTriangle_real_area (p : ℍ) (hp : 0 < p.re) :
    (volume (closedZeroInfinityTriangle p)).toReal =
      Real.pi - zeroInfinityInteriorAngle p := by
  rw [volume_closedZeroInfinityTriangle p hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (zeroInfinityInteriorAngle_mem p hp).2.le)]

theorem volume_moebius_zeroInfinityTriangle (A : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    volume ((fun z : ℍ => A • z) '' zeroInfinityTriangle p) =
      ENNReal.ofReal (Real.pi - zeroInfinityInteriorAngle p) := by
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ A) • zeroInfinityTriangle p) = _
  rw [measure_smul]
  exact volume_zeroInfinityTriangle p hp

/-- The same original orbit-surface measure applies when this actual piece is injective.
No global triangulation, cusp-area, or Gauss--Bonnet interface is supplied. -/
theorem area_projected_zeroInfinityTriangle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (p : ℍ) (hp : 0 < p.re)
    (hinj : InjOn (OrbitSurface.projection Γ) (zeroInfinityTriangle p)) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' zeroInfinityTriangle p) =
      ENNReal.ofReal (Real.pi - zeroInfinityInteriorAngle p) := by
  rw [OrbitSurface.area_image Γ (isOpen_zeroInfinityTriangle p hp).measurableSet hinj]
  exact volume_zeroInfinityTriangle p hp

end WP.Geometry.HyperbolicGaussBonnet
