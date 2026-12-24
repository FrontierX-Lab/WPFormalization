import Papers.WP.Proof.Geometry.EndpointAxisDistance

/-! The lower bound for the normalized endpoint axes is attained by
an actual pair of points in the upper half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCollar

open HyperbolicModel.Axial CyclicCoordinates

/-- The normalized two-axis distance has a minimizing connecting segment
with exact hyperbolic cosine determined by the two positive endpoints. -/
theorem exists_endpoint_axis_distance_minimum (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ s t : ℝ,
      Real.cosh (dist (axis s) (conjugateAxis (endpointFrame x y hxy) t)) =
        (x + y) / (y - x) ∧
      ∀ s' t', dist (axis s) (conjugateAxis (endpointFrame x y hxy) t) ≤
        dist (axis s') (conjugateAxis (endpointFrame x y hxy) t') := by
  have hy : 0 < y := hx.trans hxy
  have hd : 0 < y - x := sub_pos.mpr hxy
  let E := (y - x) * Real.sqrt (x / y)
  have hE : 0 < E := mul_pos hd (Real.sqrt_pos.2 (div_pos hx hy))
  let t := Real.log E
  let z := conjugateAxis (endpointFrame x y hxy) t
  let s := Real.log ‖(z : ℂ)‖
  have ht : Real.exp t = E := Real.exp_log hE
  have hSq : E ^ 2 = (y - x) ^ 2 * (x / y) := by
    dsimp [E]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hx.le hy.le)]
  let a := y / (y - x) ^ 2 * E
  let b := x / E
  have hab : a = b := by
    dsimp [a,b]
    field_simp [hd.ne',hE.ne',hy.ne']
    rw [hSq]
    field_simp [hy.ne']
  have hTransverse : z.re / z.im = a + b := by
    dsimp only [z,a,b]
    rw [endpointFrame_axis_transverse,ht]
  have hSquare : 1 + (a + b) ^ 2 - ((x + y) / (y - x)) ^ 2 = (a - b) ^ 2 := by
    dsimp [a,b]
    field_simp [hd.ne',hE.ne']
    ring
  have hRatio : 0 ≤ (x + y) / (y - x) := div_nonneg (add_nonneg hx.le hy.le) hd.le
  have hVal : Real.cosh (dist (axis s) z) = (x + y) / (y - x) := by
    rw [dist_comm,show dist z (axis s) = Real.arsinh |z.re / z.im| from dist_axis_nearest z,
      Real.cosh_arsinh,sq_abs,hTransverse]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hRatio).mp
    rw [Real.sq_sqrt (by positivity)]
    rw [hab,sub_self,zero_pow (by decide : 2 ≠ 0),sub_eq_zero] at hSquare
    simpa only [hab] using hSquare
  refine ⟨s,t,hVal,fun s' t' => ?_⟩
  have hMin := hVal.le.trans (endpoint_ratio_le_cosh_distance x y s' t' hx hxy)
  simpa only [Real.cosh_le_cosh,abs_of_nonneg dist_nonneg] using hMin

end WP.Geometry.HyperbolicCollar
