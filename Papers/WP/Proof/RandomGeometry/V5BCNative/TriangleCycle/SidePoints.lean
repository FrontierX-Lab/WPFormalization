import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.Area

/-! The exact geodesic parameter t is preserved by the literal triangle
cycle, with side j sent to the fixed backward cyclic side permutation. -/
noncomputable section
open scoped UpperHalfPlane
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry

theorem sidePoint_zero_normSq (t : ℝ) :
    Complex.normSq (sidePoint 0 t : ℂ) = (sidePoint 0 t).re := by
  have he : Real.exp (2*t) = Real.exp t ^ 2 := by rw [two_mul,Real.exp_add,pow_two]
  have hd : 1+Real.exp t ^ 2 ≠ 0 := by positivity
  norm_num [sidePoint,Complex.normSq_apply,he]
  field_simp
  ring

theorem planeTriangleCycle_side_zero (t : ℝ) :
    planeTriangleCycle (sidePoint 0 t) = sidePoint 2 t := by
  have he : Real.exp (2*t) = Real.exp t ^ 2 := by rw [two_mul,Real.exp_add,pow_two]
  have hd : 1+Real.exp t ^ 2 ≠ 0 := by positivity
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (planeTriangleCycle (sidePoint 0 t)).re = (sidePoint 2 t).re
    rw [planeTriangleCycle_re,sidePoint_zero_normSq]
    simp [sidePoint]
  · change (planeTriangleCycle (sidePoint 0 t)).im = (sidePoint 2 t).im
    rw [planeTriangleCycle_im,sidePoint_zero_normSq]
    norm_num [sidePoint,he,Real.exp_neg]
    field_simp

theorem planeTriangleCycle_side_one (t : ℝ) :
    planeTriangleCycle (sidePoint 1 t) = sidePoint 0 t := by
  have he : Real.exp (2*t) = Real.exp t ^ 2 := by rw [two_mul,Real.exp_add,pow_two]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (planeTriangleCycle (sidePoint 1 t)).re = (sidePoint 0 t).re
    rw [planeTriangleCycle_re]
    norm_num [sidePoint,Complex.normSq_apply,he]
    ring
  · change (planeTriangleCycle (sidePoint 1 t)).im = (sidePoint 0 t).im
    rw [planeTriangleCycle_im]
    norm_num [sidePoint,Complex.normSq_apply,he]
    simp only [pow_two]

theorem planeTriangleCycle_side_two (t : ℝ) :
    planeTriangleCycle (sidePoint 2 t) = sidePoint 1 t := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (planeTriangleCycle (sidePoint 2 t)).re = (sidePoint 1 t).re
    rw [planeTriangleCycle_re]
    norm_num [sidePoint,Complex.normSq_apply]
  · change (planeTriangleCycle (sidePoint 2 t)).im = (sidePoint 1 t).im
    rw [planeTriangleCycle_im]
    norm_num [sidePoint,Complex.normSq_apply,Real.exp_neg]

theorem triangleCycle_triangleSide (j : Fin 3) (t : ℝ) :
    triangleCycle (triangleSide j t) = triangleSide ((finRotate 3).symm j) t := by
  apply Subtype.ext
  change planeTriangleCycle (sidePoint j t) = sidePoint ((finRotate 3).symm j) t
  have hidx (k : Fin 3) : (finRotate 3).symm k=k+2 := by fin_cases k <;> decide
  rw [hidx]
  fin_cases j
  · exact planeTriangleCycle_side_zero t
  · exact planeTriangleCycle_side_one t
  · exact planeTriangleCycle_side_two t

end WP.V5.Brownian.BC.CyclicReroot
