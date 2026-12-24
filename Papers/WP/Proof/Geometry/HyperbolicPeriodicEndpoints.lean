import Papers.WP.Proof.Geometry.HyperbolicPeriodicLimits

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Filter

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial
open Classification CyclicCoordinates

variable (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (G : C(ℝ, ℍ)) (hG : ∀ t : ℝ, G (t + 1) = A • G t)

include hG in
/-- The actual normalized real part also tends to zero: its ratio to height
is bounded by the proved compact-period estimate. -/
theorem normalizedCurve_re_atBot :
    Tendsto (fun t : ℝ => (normalizedCurve A hA G t).re) atBot (𝓝 0) := by
  obtain ⟨C, hC, _⟩ := exists_coordinate_bounds A hA G hG
  have hbound (t : ℝ) : ‖(normalizedCurve A hA G t).re‖ ≤
      C * (normalizedCurve A hA G t).im := by
    have he : (normalizedCurve A hA G t).re =
        (coordinates A hA (G t)).1 * (normalizedCurve A hA G t).im := by
      change (normalizedCurve A hA G t).re =
        (normalizedCurve A hA G t).re / (normalizedCurve A hA G t).im *
          (normalizedCurve A hA G t).im
      rw [div_mul_cancel₀ _ (normalizedCurve A hA G t).im_ne_zero]
    rw [Real.norm_eq_abs, he, abs_mul,
      abs_of_pos (normalizedCurve A hA G t).im_pos]
    exact mul_le_mul_of_nonneg_right (hC t) (normalizedCurve A hA G t).im_pos.le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun t => norm_nonneg _) hbound
  simpa only [mul_zero] using (normalizedCurve_im_atBot A hA G hG).const_mul C

include hG in
/-- The whole normalized upper-half-plane point tends to the real origin,
not merely to the real boundary at an unspecified horizontal position. -/
theorem normalizedCurve_coe_atBot :
    Tendsto (fun t : ℝ => ((normalizedCurve A hA G t : ℍ) : ℂ)) atBot (𝓝 0) := by
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (normalizedCurve_re_atBot A hA G hG)
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (normalizedCurve_im_atBot A hA G hG)
  have hc := hr.add (hi.mul_const Complex.I)
  convert hc using 1
  · funext t
    exact (Complex.re_add_im (normalizedCurve A hA G t : ℂ)).symm
  · simp

include hG in
/-- Every actual hyperbolic equivariant continuous lift has the positive
ideal endpoint of its genuine invariant axis after the proved normalization. -/
theorem periodic_cayley_atTop :
    Tendsto (fun t : ℝ => cayley (normalizedCurve A hA G t)) atTop (𝓝 1) :=
  cayley_tendsto_of_im_atTop _ (normalizedCurve_im_atTop A hA G hG)

include hG in
/-- The other end of the same actual lift has the negative ideal endpoint. -/
theorem periodic_cayley_atBot :
    Tendsto (fun t : ℝ => cayley (normalizedCurve A hA G t)) atBot (𝓝 (-1)) :=
  cayley_tendsto_of_coe_zero _ (normalizedCurve_coe_atBot A hA G hG)

end WP.Geometry.HyperbolicBoundary
