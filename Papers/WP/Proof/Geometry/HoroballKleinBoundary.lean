import Papers.WP.Proof.Geometry.ActualVertexCyclePeriods

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- A positive actual height lower bound remains a closed polynomial restriction in the
original Klein compactification. No Jacobian or arbitrary boundary model is used. -/
theorem klein_high_height_polynomial (Y : ℝ) (hY : 0 < Y) (z : ℍ) (hz : Y < z.im) :
    Y^2 * (1-(klein z).im)^2 ≤ 1-Complex.normSq (klein z) := by
  rw [klein_one_sub_im, klein_normSq_identity]
  have hs : Y^2 ≤ z.im^2 := (sq_le_sq₀ hY.le z.im_pos.le).mpr hz.le
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤4))
    (sq_nonneg (kleinDenom z))
  convert hh using 1
  simp only [div_pow]
  ring

/-- The true Klein closure of a positive-height horoball has just infinity's original
Klein point among all ideal points. -/
theorem ideal_mem_closure_klein_height_eq_I (Y : ℝ) (hY : 0 < Y) (w : ℂ) (hw : ‖w‖ = 1)
    (hm : w ∈ closure (klein '' {z : ℍ | Y < z.im})) : w = Complex.I := by
  let S : Set ℂ := {v | Y^2 * (1-v.im)^2 ≤ 1-Complex.normSq v}
  have hS : IsClosed S := by
    apply isClosed_le
    · fun_prop
    · simp only [Complex.normSq_apply]
      fun_prop
  have hs : w ∈ S := closure_minimal (by
    rintro _ ⟨z, hz, rfl⟩
    exact klein_high_height_polynomial Y hY z hz) hS hm
  have hn : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw]; norm_num
  change Y^2 * (1-w.im)^2 ≤ 1-Complex.normSq w at hs
  rw [hn, sub_self] at hs
  have hsq : (1-w.im)^2 ≤ 0 := by
    by_contra hh
    have hp := mul_pos (sq_pos_of_pos hY) (lt_of_not_ge hh)
    linarith
  have hi : w.im = 1 := by nlinarith [sq_nonneg (1-w.im)]
  have hr : w.re = 0 := by rw [Complex.normSq_apply] at hn; nlinarith [sq_nonneg w.re]
  exact Complex.ext (by simpa using hr) (by simpa using hi)

theorem klein_image_framed_height (P : SL(2, ℝ)) (Y : ℝ) :
    klein '' {z : ℍ | Y < (P⁻¹ • z).im} =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) '' (klein '' {z : ℍ | Y < z.im}) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨klein (P⁻¹ • z), ⟨P⁻¹ • z, hz, rfl⟩, ?_⟩
    rw [kleinAction_klein]
    change klein (P • (P⁻¹ • z)) = klein z
    rw [smul_inv_smul]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨P • z, ?_, ?_⟩
    · change Y < (P⁻¹ • (P • z)).im
      rw [inv_smul_smul]
      exact hz
    · rw [kleinAction_klein]
      rfl

/-- The ideal point of an actual framed horoball is exactly κP(I), with the original
SL action transported by its accepted continuous closed-disk rational formula. -/
theorem ideal_mem_closure_klein_framed_height (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (w : ℂ) (hw : ‖w‖ = 1) (hm : w ∈ closure (klein '' {z : ℍ | Y < (P⁻¹ • z).im})) :
    w = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P
  have hs : klein '' {z : ℍ | Y < z.im} ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z, _, rfl⟩
    simpa using (klein_norm_lt_one z).le
  rw [klein_image_framed_height, ← kleinAction_image_closure g _ hs] at hm
  obtain ⟨v, hv, he⟩ := hm
  have hvnorm : ‖v‖ ≤ 1 := by
    have hh := closure_minimal hs isClosed_closedBall hv
    simpa using hh
  have hv1 : ‖v‖= 1 := (kleinAction_norm_one_iff g hvnorm).mp (he ▸ hw)
  rw [ideal_mem_closure_klein_height_eq_I Y hY v hv1 hv] at he
  exact he.symm

end WP.Geometry.HyperbolicDirichlet
