import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialCornerSeparation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanHomeomorph

/-! The actual compact cuff segment has finitely many physical tiles.
On the normalized cuff axis, each crossing time is read in its exact
real endpoint coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

/-- Every compact subsegment of an actual cuff lift meets only finitely
many original triangles of the physical lifted fan. -/
theorem actual_origin_axial_strip_meets_finite_triangles
    {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)
    (B : SL(2, ℝ)) (a b : ℝ) :
    {t : ActualOriginLiftedFanCell S i | ∃ r ∈ Icc a b,
      klein (B • axis r) ∈ actualOriginLiftedFanTriangle S i t}.Finite := by
  let f (r : ℝ) := klein (B • axis r)
  let K := f '' Icc a b
  have hf : Continuous f := continuous_klein.comp
    ((isometry_smul ℍ B).continuous.comp isometry_axis.continuous)
  have hK : IsCompact K := isCompact_Icc.image hf
  have hDisk : K ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨r,_,rfl⟩
    simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one (B • axis r)
  apply (actual_origin_lifted_fan_locally_finite S i K hK hDisk).subset
  rintro t ⟨r,hr,ht⟩
  exact ⟨f r,ht,⟨r,hr,rfl⟩⟩

/-- The arclength coordinate of the literal crossing of one finite
ideal side with the standard original cuff axis. -/
def actualOriginAxisCrossingParameter (x y : ℝ) : ℝ :=
  Real.log (Real.sqrt (-(x*y)))

private theorem actual_origin_axis_crossing_parameter_height {x y : ℝ}
    (hx : x < 0) (hy : 0 < y) :
    (axis (actualOriginAxisCrossingParameter x y)).im ^ 2 = -(x*y) := by
  have hp : 0 < -(x*y) := neg_pos.mpr (mul_neg_of_neg_of_pos hx hy)
  rw [axis_im,actualOriginAxisCrossingParameter,Real.exp_log (Real.sqrt_pos.mpr hp),
    Real.sq_sqrt hp.le]

/-- The literal ideal side crosses the normalized cuff at the stated
physical arclength, strictly inside its open ideal chord. -/
theorem actual_origin_axis_crossing_parameter_mem_open_chord
    {x y : ℝ} (hx : x < 0) (hy : 0 < y) :
    klein (axis (actualOriginAxisCrossingParameter x y)) ∈
      openSegment ℝ (finiteKleinIdeal x) (finiteKleinIdeal y) := by
  let D := (y-x)*(1-x*y)
  let a := y*(1+x^2)/D
  let b := -x*(1+y^2)/D
  have hP : x*y < 0 := mul_neg_of_neg_of_pos hx hy
  have hD : 0 < D := mul_pos (sub_pos.mpr (hx.trans hy)) (by linarith)
  have hAB : a+b = 1 := by
    dsimp only [a,b]
    rw [←add_div]
    apply (div_eq_iff hD.ne').mpr
    dsimp only [D]
    ring
  refine ⟨a,b,div_pos (mul_pos hy (by positivity)) hD,
    div_pos (mul_pos (neg_pos.mpr hx) (by positivity)) hD,hAB,?_⟩
  have hX : 0 < 1+x^2 := by positivity
  have hY : 0 < 1+y^2 := by positivity
  apply Complex.ext
  · simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    change a*(2*x/(1+x^2))+b*(2*y/(1+y^2)) =
      2*(axis (actualOriginAxisCrossingParameter x y)).re / _
    rw [axis_re,mul_zero,zero_div]
    dsimp only [a,b]
    field_simp [hX.ne',hY.ne',hD.ne']
    ring
  · simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]
    change a*((x^2-1)/(1+x^2))+b*((y^2-1)/(1+y^2)) =
      (((axis (actualOriginAxisCrossingParameter x y)).re)^2 +
        ((axis (actualOriginAxisCrossingParameter x y)).im)^2-1) /
      kleinDenom (axis (actualOriginAxisCrossingParameter x y))
    rw [kleinDenom,axis_re,zero_pow (by decide),zero_add,
      actual_origin_axis_crossing_parameter_height hx hy]
    have ha : a*((x^2-1)/(1+x^2)) = y*(x^2-1)/D := by
      dsimp only [a]
      field_simp [hX.ne',hD.ne']
    have hb : b*((y^2-1)/(1+y^2)) = -x*(y^2-1)/D := by
      dsimp only [b]
      field_simp [hY.ne',hD.ne']
    rw [ha,hb,←add_div,show y*(x^2-1)+ -x*(y^2-1) = (y-x)*(-(x*y)-1) by ring]
    change (y-x)*(-(x*y)-1)/((y-x)*(1-x*y)) = (-(x*y)-1)/(-(x*y)+1)
    rw [mul_div_mul_left _ _ (sub_ne_zero.mpr (hx.trans hy).ne')]
    congr 1
    ring

/-- A true crossed ideal side has only one intersection with the
normalized physical cuff axis. -/
theorem actual_origin_axis_crossing_parameter_unique {x y r : ℝ}
    (hx : x < 0) (hy : 0 < y)
    (hr : klein (axis r) ∈ openSegment ℝ (finiteKleinIdeal x) (finiteKleinIdeal y)) :
    r = actualOriginAxisCrossingParameter x y := by
  obtain ⟨a,b,_,_,hAB,hR⟩ := hr
  obtain ⟨c,d,_,_,hCD,hK⟩ := actual_origin_axis_crossing_parameter_mem_open_chord hx hy
  let X := (finiteKleinIdeal x).re
  let Y := (finiteKleinIdeal y).re
  have hX : X < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hY : 0 < Y := div_pos (by positivity) (by positivity)
  have hAR : a*X+b*Y = 0 := by
    have he := congrArg Complex.re hR
    simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at he
    change a*X+b*Y = 2*(axis r).re / kleinDenom (axis r) at he
    simpa only [axis_re,mul_zero,zero_div] using he
  have hCR : c*X+d*Y = 0 := by
    have he := congrArg Complex.re hK
    simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at he
    change c*X+d*Y = 2*(axis (actualOriginAxisCrossingParameter x y)).re / _ at he
    simpa only [axis_re,mul_zero,zero_div] using he
  have hCoeff : (a-c)*(X-Y) = 0 := by linear_combination hAR-hCR-Y*(hAB-hCD)
  have hac : a = c := sub_eq_zero.mp
    ((mul_eq_zero.mp hCoeff).resolve_right (sub_ne_zero.mpr (hX.trans hY).ne))
  have hbd : b = d := by linarith only [hac,hAB,hCD]
  apply isometry_axis.injective
  apply klein_injective
  rw [←hR,←hK,hac,hbd]

end WP.V5.Brownian.BC
