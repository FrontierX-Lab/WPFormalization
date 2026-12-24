import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.BoundedSlope
import Papers.WP.Proof.Geometry.AxisTubeCoordinates
import Papers.WP.Proof.Geometry.ActualConvexBoundaryComponents

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CollarLifted
open Set Metric WP.Geometry.HyperbolicModel.Axial

/-- A complete genuine hyperbolic line cannot remain in a bounded-width tube
about the vertical line unless it is that same line. This concerns actual H²
lines, without a surface lift, collar exit or intersection bound as a premise. -/
theorem normalized_line_eq_of_bounded_tube (Q : SL(2, ℝ)) (w : ℝ)
    (hbound : ∀ t : ℝ, infDist (Q • axis t) (range axis) ≤ w) :
    range (conjugateAxis Q) = range axis := by
  have hslope : ∀ x : ℝ, 0 < x →
      |(Q 0 0*Q 1 0)*x+(Q 0 1*Q 1 1)/x| ≤ Real.sinh w := by
    intro x hx
    have hh := Real.sinh_le_sinh.mpr (hbound (Real.log x))
    rw [CyclicCoordinates.infDist_axis,Real.sinh_arsinh,
      WP.Geometry.HyperbolicCollar.smul_axis_re_div_im,Real.exp_log hx] at hh
    exact hh
  obtain ⟨hac,hbd⟩ := coefficients_zero_of_bounded_linear_inverse _ _ _ hslope
  have hsub : range (conjugateAxis Q) ⊆ range (conjugateAxis (1 : SL(2, ℝ))) := by
    rintro _ ⟨t,rfl⟩
    have hz : (Q • axis t).re = 0 := by
      have hs : (Q • axis t).re/(Q • axis t).im = 0 := by
        rw [WP.Geometry.HyperbolicCollar.smul_axis_re_div_im,hac,hbd]
        simp
      exact (div_eq_zero_iff.mp hs).resolve_right (Q • axis t).im_ne_zero
    obtain ⟨s,hs⟩ := WP.Geometry.HyperbolicCollar.mem_range_axis_iff _ |>.mpr hz
    refine ⟨s,?_⟩
    simpa only [conjugateAxis,one_smul] using hs
  have heq := WP.Geometry.HyperbolicModel.ConvexDomain.geodesicLine_eq_of_subset Q 1 hsub
  have hone : conjugateAxis (1 : SL(2, ℝ)) = axis := by
    funext t
    exact one_smul (SL(2, ℝ)) (axis t)
  rw [hone] at heq
  exact heq

/-- The same genuine H² statement in arbitrary actual SL frames. -/
theorem line_eq_of_bounded_tube (P Q : SL(2, ℝ)) (w : ℝ)
    (hbound : ∀ t : ℝ, infDist (conjugateAxis Q t) (range (conjugateAxis P)) ≤ w) :
    range (conjugateAxis Q) = range (conjugateAxis P) := by
  let R : SL(2, ℝ) := P⁻¹*Q
  have hnorm (t : ℝ) : infDist (R • axis t) (range axis) ≤ w := by
    have he := Metric.infDist_image (isometry_smul ℍ P) (x := R • axis t) (t := range axis)
    have hset : (fun z : ℍ => P • z) '' range axis = range (conjugateAxis P) := by
      rw [←Set.range_comp]
      rfl
    rw [hset] at he
    have hact : P • (R • axis t) = conjugateAxis Q t := by
      dsimp [R,conjugateAxis]
      rw [mul_smul,smul_inv_smul]
    rw [hact] at he
    rw [←he]
    exact hbound t
  have hn := normalized_line_eq_of_bounded_tube R w hnorm
  have him := congrArg (fun A : Set ℍ => (fun z : ℍ => P • z) '' A) hn
  have hl : (fun z : ℍ => P • z) '' range (conjugateAxis R) = range (conjugateAxis Q) := by
    rw [←Set.range_comp]
    congr 1
    funext t
    dsimp [R,conjugateAxis]
    rw [mul_smul,smul_inv_smul]
  have hr : (fun z : ℍ => P • z) '' range axis = range (conjugateAxis P) := by
    rw [←Set.range_comp]
    rfl
  rwa [hl,hr] at him

end WP.V5.Stage1.CollarLifted
