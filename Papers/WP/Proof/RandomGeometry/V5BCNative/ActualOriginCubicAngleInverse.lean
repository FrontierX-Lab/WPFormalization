import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinOrderedAngles

/-! The inverse Euclidean angle formula for an arbitrary original
positive center in an ordered ideal-triangle frame. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace WP.V5.Brownian.BC

/-- The two strict BC child angles read from a center in the genuine
ordered frame with ideal corners zero, one and infinity. -/
def actualOriginCenterAngles (z : ℍ) : ℝ × ℝ :=
  (Complex.arg (1 - star (z : ℂ)),Complex.arg (z : ℂ))

private theorem actual_origin_arg_mem_upper (z : ℂ) (hz : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩
  intro h
  have hs := Complex.norm_mul_sin_arg z
  rw [←h,Real.sin_zero,mul_zero] at hs
  exact hz.ne' hs.symm

/-- Any positive actual center in that frame yields strict local angles
and the exact Euclidean radii and center formulas used by the BC pieces. -/
theorem actual_origin_center_angles_readout (z : ℍ) :
    let p := actualOriginCenterAngles z
    let x := (z : ℂ)
    let y := 1 - star x
    0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < Real.pi ∧
      Real.sin p.1 / Real.sin (p.1+p.2) = ‖x‖ ∧
      Real.sin p.2 / Real.sin (p.1+p.2) = ‖y‖ ∧
      z.re = (Real.sin p.1 / Real.sin (p.1+p.2))*Real.cos p.2 ∧
      z.im = (Real.sin p.1 / Real.sin (p.1+p.2))*Real.sin p.2 := by
  intro p x y
  have hxI : x.im = z.im := rfl
  have hyI : y.im = z.im := by simp [y,x]
  have hyR : y.re = 1-z.re := by simp [y,x]
  have hxP : 0 < x.im := hxI.symm ▸ z.im_pos
  have hyP : 0 < y.im := hyI.symm ▸ z.im_pos
  have hX₀ : x ≠ 0 := fun he => hxP.ne' (by rw [he,Complex.zero_im])
  have hY₀ : y ≠ 0 := fun he => hyP.ne' (by rw [he,Complex.zero_im])
  have hX := norm_pos_iff.mpr hX₀
  have hY := norm_pos_iff.mpr hY₀
  have ha : 0 < p.1 ∧ p.1 < Real.pi := actual_origin_arg_mem_upper y hyP
  have hb : 0 < p.2 ∧ p.2 < Real.pi := actual_origin_arg_mem_upper x hxP
  have hSinA : Real.sin p.1 = z.im/‖y‖ := (Complex.sin_arg y).trans (congrArg (· / ‖y‖) hyI)
  have hSinB : Real.sin p.2 = z.im/‖x‖ := (Complex.sin_arg x).trans (congrArg (· / ‖x‖) hxI)
  have hCosA : Real.cos p.1 = (1-z.re)/‖y‖ :=
    (Complex.cos_arg hY₀).trans (congrArg (· / ‖y‖) hyR)
  have hCosB : Real.cos p.2 = z.re/‖x‖ := Complex.cos_arg hX₀
  have hSum : Real.sin (p.1+p.2) = z.im/(‖x‖*‖y‖) := by
    rw [Real.sin_add,hSinA,hSinB,hCosA,hCosB]
    field_simp [hX.ne',hY.ne']
    ring
  have hSumPos : 0 < Real.sin (p.1+p.2) := hSum.symm ▸ div_pos z.im_pos (mul_pos hX hY)
  have hPi : p.1+p.2 < Real.pi := by
    by_contra! hGe
    have hNonneg := Real.sin_nonneg_of_nonneg_of_le_pi (x := p.1+p.2-Real.pi)
      (by linarith only [hGe]) (by linarith only [ha.2,hb.2])
    have hS := Real.sin_add_pi (p.1+p.2-Real.pi)
    rw [sub_add_cancel] at hS
    linarith only [hNonneg,hS,hSumPos]
  have hR : Real.sin p.1 / Real.sin (p.1+p.2) = ‖x‖ := by
    rw [hSinA,hSum]
    field_simp [hX.ne',hY.ne',z.im_pos.ne']
  have hT : Real.sin p.2 / Real.sin (p.1+p.2) = ‖y‖ := by
    rw [hSinB,hSum]
    field_simp [hX.ne',hY.ne',z.im_pos.ne']
  refine ⟨ha.1,hb.1,hPi,hR,hT,?_,?_⟩
  · rw [hR]
    exact (Complex.norm_mul_cos_arg x).symm
  · rw [hR]
    exact (Complex.norm_mul_sin_arg x).symm

/-- The strict order of two genuine cubic centers on opposite sides of
their common comparison semicircle is the BC angle inequality. -/
theorem actual_origin_adjacent_seam_angle_sum_lt_pi (θ φ ρ : ℝ)
    (hθ : 0 < θ ∧ θ < Real.pi) (hφ : 0 < φ ∧ φ < Real.pi)
    (hρ : 0 < ρ) (hOrder : -ρ * Real.cos φ < ρ * Real.cos θ) :
    θ+φ < Real.pi := by
  have hComp : Real.cos (Real.pi-φ) < Real.cos θ := by
    rw [Real.cos_pi_sub]
    exact lt_of_mul_lt_mul_left (by simpa only [neg_mul,←mul_neg] using hOrder) hρ.le
  have hLt : θ < Real.pi-φ := by
    by_contra! hGe
    have hθ' : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le,hθ.2.le⟩
    have hφ' : Real.pi-φ ∈ Set.Icc 0 Real.pi := ⟨by linarith,by linarith⟩
    exact hComp.not_ge (Real.strictAntiOn_cos.antitoneOn hφ' hθ' hGe)
  linarith

end WP.V5.Brownian.BC
