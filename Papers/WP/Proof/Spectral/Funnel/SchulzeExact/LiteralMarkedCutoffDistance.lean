import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderSameSideDisplacement
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.ClassHeight
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates

/-! The retained physical cutoff has one continuous displacement readout
through the pinched endpoint, in the actual primitive group. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel Axial Classification CyclicCoordinates AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCompactCore WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps

/-- The absolute physical transverse coordinate is read from the length
and the actual primitive displacement. At zero it is reciprocal height. -/
def literalMarkedAreaOfDisplacement (s : ℝ≥0) (d : ℝ) : ℝ :=
  Real.sqrt ((Real.sinh (d / 2) / cylinderAngularSlope s 1)^2 - (s : ℝ)^2)

private theorem literalMarkedArea_slope_ne (s : ℝ≥0) : cylinderAngularSlope s 1 ≠ 0 := by
  have h := cylinderAngularSlope_square_lower (s : ℝ) 1 s.property
  intro hz
  rw [hz] at h
  norm_num at h

/-- Exact physical area distance is continuous at every waist, including
where the marked primitive is the cofinite endpoint parabolic. -/
theorem continuous_literalMarkedAreaOfDisplacement :
    Continuous (fun p : ℝ≥0 × ℝ => literalMarkedAreaOfDisplacement p.1 p.2) := by
  have hSlope : Continuous (fun p : ℝ≥0 × ℝ => cylinderAngularSlope p.1 1) :=
    continuous_cylinderAngularSlope.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
  have hRatio := (Real.continuous_sinh.comp (continuous_snd.div_const (2 : ℝ))).div hSlope
    (fun p => literalMarkedArea_slope_ne p.1)
  exact Real.continuous_sqrt.comp ((hRatio.pow 2).sub ((continuous_subtype_val.comp continuous_fst).pow 2))

private theorem literalMarkedArea_slope_mul (s : ℝ≥0) :
    (s : ℝ) * cylinderAngularSlope s 1 = Real.sinh ((s : ℝ) / 2) := by
  have h := sub_smul_dslope_of_zero Real.sinh_zero ((s : ℝ)/2)
  simp only [sub_zero,smul_eq_mul] at h
  simpa only [cylinderAngularSlope,mul_one,← mul_assoc,mul_one_div] using h

private theorem two_cosh_half_displacement (d : ℝ) :
    Real.cosh d = 1+2*Real.sinh (d/2)^2 := by
  have h := Real.cosh_two_mul (d/2)
  rw [show 2*(d/2) = d by ring] at h
  linarith only [h,Real.cosh_sq_sub_sinh_sq (d/2)]

/-- At a genuine positive waist the distance readout is the absolute
physical transverse coordinate of the original signed collar. -/
theorem literal_positive_marked_areaOfDisplacement (s : ℝ≥0)
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (hL : translationLength A = s) (z : ℍ) :
    literalMarkedAreaOfDisplacement s (dist z (A • z)) = (s : ℝ)*|(coordinates A hA z).1| := by
  let d := dist z (A • z)
  let v := (coordinates A hA z).1
  let q := cylinderAngularSlope s 1
  have hC := cosh_hyperbolic_displacement A hA z
  rw [hL] at hC
  change Real.cosh d = Real.cosh (s : ℝ) + (Real.cosh (s : ℝ)-1)*v^2 at hC
  rw [two_cosh_half_displacement d,two_cosh_half_displacement (s : ℝ)] at hC
  have hSq : Real.sinh (d/2)^2 = Real.sinh ((s : ℝ)/2)^2*(1+v^2) := by
    linarith only [hC]
  have hRad : (Real.sinh (d/2)/q)^2 - (s : ℝ)^2 = ((s : ℝ)*|v|)^2 := by
    rw [div_pow,hSq,← literalMarkedArea_slope_mul s]
    change (((s : ℝ)*q)^2*(1+v^2))/q^2 - (s : ℝ)^2 = ((s : ℝ)*|v|)^2
    rw [mul_pow (s : ℝ) q,mul_pow (s : ℝ) |v|,sq_abs]
    field_simp [show q ≠ 0 from literalMarkedArea_slope_ne s]
    ring
  change Real.sqrt ((Real.sinh (d/2)/q)^2 - (s : ℝ)^2) = _
  rw [hRad,Real.sqrt_sq_eq_abs]
  change abs ((s : ℝ) * abs v) = (s : ℝ) * abs v
  exact abs_of_nonneg (mul_nonneg s.property (abs_nonneg v))

/-- The same distance readout in the cofinite limiting cusp is the
reciprocal height in its actual original width-one frame. -/
theorem literal_endpoint_marked_areaOfDisplacement (P A : SL(2, ℝ))
    (b : ℝ) (hb : |b| = 1)
    (hA : inFrame P A = unipotent b ∨ inFrame P A = -unipotent b) (z : ℍ) :
    literalMarkedAreaOfDisplacement 0 (dist z (A • z)) = ((P⁻¹ • z).im)⁻¹ := by
  let d := dist z (A • z)
  have h0 : cylinderAngularSlope 0 1 = 1/2 := by
    simp [cylinderAngularSlope,dslope_same,Real.deriv_sinh]
  have hHeight := normalized_height_of_parabolic_displacement P A b (fun he => by simp [he] at hb) hA z
  rw [hb,div_one] at hHeight
  change uniformHeight (d/2) = (P⁻¹ • z).im at hHeight
  have hHeight' := congrArg Inv.inv hHeight
  rw [uniformHeight,one_div,inv_inv] at hHeight'
  change Real.sqrt ((Real.sinh (d/2)/cylinderAngularSlope 0 1)^2 - (0 : ℝ)^2) = _
  rw [h0,show (0 : ℝ)^2 = 0 by norm_num,sub_zero,Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by have hd : 0 ≤ d := dist_nonneg; positivity)]
  calc
    _ = 2*Real.sinh (d/2) := by ring
    _ = _ := hHeight'

end WP.V5.Spectral.SchulzeExact
