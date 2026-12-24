import Papers.WP.Proof.Topology.Clutching.MarkedCotangentClutching
import Mathlib.MeasureTheory.Integral.CircleIntegral

noncomputable section
namespace WP.Geometry.MarkedClutching
open ProjectiveNodal ProjectiveLineBundle MarkedFubiniStudy
open Complex Real Metric
open scoped Circle

lemma frameTransition_logDerivative (a : Fin 4) (z : ℂ) :
    deriv (frameTransition a) z / frameTransition a z = z⁻¹ := by
  have he : frameTransition a = id := funext (frameTransition_eq a)
  rw [he]
  change deriv (fun z : ℂ => z) z / z = z⁻¹
  rw [deriv_id'',one_div]

lemma coordinateTransition_logDerivative (a : Fin 4) (z : ℂ) :
    deriv (coordinateTransition a) z / coordinateTransition a z = -z⁻¹ := by
  have he : coordinateTransition a = fun z => z⁻¹ := funext (coordinateTransition_eq a)
  rw [he,deriv_inv]
  by_cases hz : z = 0
  · simp [hz]
  · field_simp

lemma frameTransition_circleIntegral (a : Fin 4) (R : ℝ) (hR : 0 < R) :
    (∮ z in C(0,R), deriv (frameTransition a) z / frameTransition a z) = 2 * Real.pi * Complex.I := by
  simp_rw [frameTransition_logDerivative]
  simpa using circleIntegral.integral_sub_inv_of_mem_ball (c:=0) (w:=0)
    (Metric.mem_ball_self hR)

lemma coordinateTransition_circleIntegral (a : Fin 4) (R : ℝ) (hR : 0 < R) :
    (∮ z in C(0,R), deriv (coordinateTransition a) z / coordinateTransition a z) =
      -(2 * Real.pi * Complex.I) := by
  simp_rw [coordinateTransition_logDerivative]
  have he : (fun z : ℂ => -z⁻¹) = fun z => (-1 : ℂ) * z⁻¹ := by
    funext z
    exact (neg_one_mul _).symm
  rw [he,circleIntegral.integral_const_mul,neg_one_mul]
  congr 1
  simpa using circleIntegral.integral_sub_inv_of_mem_ball (c:=0) (w:=0)
    (Metric.mem_ball_self hR)

/-- The analytic logarithmic-derivative computation agrees with the actual covering-lift
winding of the frame clutching loop. No Chern class is defined by this equality. -/
lemma frame_integral_eq_winding (a : Fin 4) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(0,1), deriv (frameTransition a) z / frameTransition a z) =
        (WP.CircleLift.winding (frameLoop a) : ℂ) := by
  rw [frameTransition_circleIntegral a 1 (by norm_num),frame_winding]
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [inv_mul_cancel₀ hne]
  norm_num

lemma coordinate_integral_eq_winding (a : Fin 4) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(0,1), deriv (coordinateTransition a) z / coordinateTransition a z) =
        (WP.CircleLift.winding (coordinateLoop a) : ℂ) := by
  rw [coordinateTransition_circleIntegral a 1 (by norm_num),coordinate_winding]
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [mul_neg,inv_mul_cancel₀ hne]
  norm_num

/-- Agreement of two independently constructed quantities for this actual marked line.
This equality does not supply a general Chern--Weil or degree classification theorem. -/
lemma marked_curvature_integral_eq_clutching_winding (a : Fin 4) (i : Bool) :
    (∫ z : ℂ, (Complex.I/(2*Real.pi)*markedCurvatureCoefficient a i z).re) =
      (WP.CircleLift.winding (frameLoop a) : ℝ) := by
  rw [markedCurvatureCoefficient_integral,frame_winding]
  norm_num

end WP.Geometry.MarkedClutching
