import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCofiniteNullSupport

/-! An arbitrary physical Klein ideal point has an actual SL frame,
including the original infinity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

/-- Each point of the actual Klein ideal circle is reached from infinity
by a genuine orientation-preserving SL transformation. -/
theorem actual_klein_ideal_frame_exists (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ Q : SL(2, ℝ), kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I = u := by
  by_cases hU : u = Complex.I
  · refine ⟨1,?_⟩
    rw [hU,map_one]
    exact kleinAction_one_closed (by norm_num [mem_closedBall,dist_zero_right])
  have hNorm : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hu
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    simpa only [pow_two,one_mul] using h
  have hIm : u.im < 1 := by
    apply lt_of_le_of_ne ((Complex.im_le_norm u).trans_eq hu)
    intro h
    have hRe : u.re = 0 := by nlinarith only [hNorm,h]
    exact hU (Complex.ext (hRe.trans Complex.I_re.symm) (h.trans Complex.I_im.symm))
  let x := u.re / (1 - u.im)
  let Q : SL(2, ℝ) := ⟨!![x,-1;1,0],by norm_num [Matrix.det_fin_two]⟩
  have hD : 0 < 1 - u.im := sub_pos.mpr hIm
  have hR : x ^ 2 + 1 = 2 / (1 - u.im) := by
    dsimp only [x]
    field_simp [hD.ne']
    nlinarith only [hNorm]
  have hQ : originKleinPole Q⁻¹ = ⟨2*x/(x^2+1),(x^2-1)/(x^2+1)⟩ := by
    have h₀ : Q⁻¹ 1 0 = -1 := by simp [Q,Matrix.SpecialLinearGroup.SL2_inv_expl]
    have h₁ : Q⁻¹ 1 1 = x := by simp [Q,Matrix.SpecialLinearGroup.SL2_inv_expl]
    unfold originKleinPole
    rw [h₀,h₁]
    apply Complex.ext <;> simp only <;> ring
  refine ⟨Q,?_⟩
  have hK := originKleinPole_eq_actual_ideal_point Q⁻¹
  rw [inv_inv,hQ] at hK
  rw [←hK]
  apply Complex.ext
  · change 2 * x / (x ^ 2 + 1) = u.re
    rw [hR]
    dsimp only [x]
    field_simp [hD.ne']
  · change (x ^ 2 - 1) / (x ^ 2 + 1) = u.im
    have he : (x ^ 2 - 1) / (x ^ 2 + 1) = 1 - 2 / (x ^ 2 + 1) := by
      field_simp [show x ^ 2 + 1 ≠ 0 by positivity]
      ring
    rw [he,hR]
    field_simp [hD.ne']
    ring

end WP.V5.Brownian.BC
