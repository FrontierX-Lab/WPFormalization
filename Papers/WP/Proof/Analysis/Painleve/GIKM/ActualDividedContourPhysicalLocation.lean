import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedContourJunctions

/-! The literal exterior geometry determines the original side of every
nonjunction point of the divided spectral contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix Metric Set ActualAiry

/-- Outside the matching disk, the literal shifted exterior half-line lies on the closed ray. -/
theorem actualDividedExteriorSupport_of_shifted_halfLine {a ρ : ℝ} {z : ℂ} (upper : Bool)
    (hIm : 0 ≤ (if upper then 1 else -1 : ℝ) * z.im)
    (hLine : Real.sqrt 3 * (z.re + 2 * a) + (if upper then 1 else -1 : ℝ) * z.im = 0)
    (hN : a * ρ ≤ ‖z + 2 * (a : ℂ)‖) : z ∈ actualDividedExteriorSupport a ρ upper := by
  let t := -(z.re + 2 * a)
  have hA : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ht : 0 ≤ t := by
    by_contra! ht
    have hT : 0 < z.re + 2 * a := by dsimp [t] at ht; linarith
    linarith [mul_pos hA hT]
  have hZ : actualExteriorHolomorphicChart a upper (t : ℂ) = z := by
    rw [actualExteriorHolomorphicChart_real]
    cases upper
    · apply Complex.ext
      · simp [kapaevPhysicalLowerRay, t]
      · simp [kapaevPhysicalLowerRay, t] at *
        linarith only [hLine]
    · apply Complex.ext
      · simp [kapaevPhysicalUpperRay, t]
      · simp [kapaevPhysicalUpperRay, t] at *
        linarith only [hLine]
  have hAbs : ‖z + 2 * (a : ℂ)‖ = 2 * t := by
    rw [← hZ, actualExteriorHolomorphicChart, sub_add_cancel, norm_mul,
      norm_actualExteriorDirection, norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [hAbs] at hN
  rw [actualDividedExteriorSupport_eq_image]
  refine ⟨t, ?_, hZ⟩
  change a * ρ / 2 ≤ t
  linarith only [hN]

/-- Away from the five endpoints, the original circle lies off every deformed Stokes ray. -/
theorem actualDividedCircle_off_spectral_off_junction {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {z : ℂ}
    (hC : z ∈ sphere (-2 * (a : ℂ)) (a * ρ)) (hJ : z ∉ actualDividedJunctions a ρ) :
    z ∉ kapaevDeformedSpectralContour a := by
  have hN : ‖z + 2 * (a : ℂ)‖ = a * ρ := by
    rw [mem_sphere, dist_eq_norm, show z - (-2 * (a : ℂ)) = z + 2 * (a : ℂ) by ring] at hC
    exact hC
  rintro (((hS | hR) | hU) | hL)
  · exact notMem_actualDividedCircleSupport_of_saddle h hS hC
  · apply hJ
    have hz : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hR.1])
    have hAbs : |z.re + 2 * a| = a * ρ := by
      have hZ : z + 2 * (a : ℂ) = ((z.re + 2 * a : ℝ) : ℂ) := calc
        _ = (z.re : ℂ) + 2 * (a : ℂ) := congrArg (· + 2 * (a : ℂ)) hz.symm
        _ = _ := by rw [ofReal_add, ofReal_mul, ofReal_ofNat]
      rw [hZ, norm_real, Real.norm_eq_abs] at hN
      exact hN
    rcases le_or_gt 0 (z.re + 2 * a) with hs | hs
    · rw [abs_of_nonneg hs] at hAbs
      have hReal : z.re = a * ρ - 2 * a := by linarith only [hAbs]
      rw [← hz, hReal]
      simp [actualDividedJunctions]
    · rw [abs_of_neg hs] at hAbs
      have hReal : z.re = -2 * a - a * ρ := by linarith only [hAbs]
      rw [← hz, hReal]
      simp [actualDividedJunctions]
  · apply hJ
    change 0 ≤ z.im ∧ Real.sqrt 3 * (z.re + 2 * a) + z.im = 0 at hU
    have hE := actualDividedExteriorSupport_of_shifted_halfLine true
      (by simpa using hU.1) (by simpa using hU.2) hN.ge
    rw [actualDividedExterior_circle_inter_eq_endpoint h hE hC]
    simp [actualDividedJunctions]
  · apply hJ
    change z.im ≤ 0 ∧ Real.sqrt 3 * (z.re + 2 * a) - z.im = 0 at hL
    have hE := actualDividedExteriorSupport_of_shifted_halfLine false
      (by simpa using hL.1) (by simpa [sub_eq_add_neg] using hL.2) hN.ge
    rw [actualDividedExterior_circle_inter_eq_endpoint h hE hC]
    simp [actualDividedJunctions]

/-- The matching-circle branch at a nonjunction point lies on the original slit and Airy cones. -/
theorem actualDividedCircle_slit_and_cone_off_junction {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {z : ℂ}
    (hC : z ∈ sphere (-2 * (a : ℂ)) (a * ρ)) (hJ : z ∉ actualDividedJunctions a ρ) :
    z + 2 * (a : ℂ) ∈ slitPlane ∧ ∃ k : Fin 4, z + 2 * (a : ℂ) ∈ airyCone k := by
  have hOff := actualDividedCircle_off_spectral_off_junction h hC hJ
  have hR : z.re < a := by
    have he : ‖z + 2 * (a : ℂ)‖ = a * ρ := by
      rw [mem_sphere, dist_eq_norm, show z - (-2 * (a : ℂ)) = z + 2 * (a : ℂ) by ring] at hC
      exact hC
    have hScale : a * ρ ≤ a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
    have hRe := re_le_norm (z + 2 * (a : ℂ))
    rw [he] at hRe
    norm_num [add_re, mul_re] at hRe
    linarith [h.positiveScale]
  have hIm : z.im ≠ 0 := fun hi => hOff (Or.inl (Or.inl (Or.inr ⟨hi, hR.le⟩)))
  have hRe : (z + 2 * (a : ℂ)).re = z.re + 2 * a := by simp [add_re, mul_re]
  have hImag : (z + 2 * (a : ℂ)).im = z.im := by simp [add_im, mul_im]
  refine ⟨Or.inr (by rw [hImag]; exact hIm), ?_⟩
  obtain ⟨j, hj⟩ := exists_kapaevDeformedSpectralSector_of_offContour h.positiveScale hOff
  fin_cases j
  · have hSide : z ∈ saddlePlusSide a := hj
    obtain ⟨q, hq⟩ := saddleContour_height_surjective h.positiveScale z.im
    exact (((saddleContour_re_lower h.positiveScale q).trans_lt (hSide q hq)).not_gt hR).elim
  · refine ⟨2, ?_⟩
    change 0 < (z + 2 * (a : ℂ)).im ∧
      0 < Real.sqrt 3 * (z + 2 * (a : ℂ)).re + (z + 2 * (a : ℂ)).im
    rw [hRe, hImag]
    exact hj.2
  · refine ⟨3, ?_⟩
    change 0 < (z + 2 * (a : ℂ)).im ∧
      Real.sqrt 3 * (z + 2 * (a : ℂ)).re + (z + 2 * (a : ℂ)).im < 0
    rw [hRe, hImag]
    exact hj.2
  · refine ⟨0, ?_⟩
    change (z + 2 * (a : ℂ)).im < 0 ∧
      Real.sqrt 3 * (z + 2 * (a : ℂ)).re - (z + 2 * (a : ℂ)).im < 0
    rw [hRe, hImag]
    exact hj.2
  · refine ⟨1, ?_⟩
    change (z + 2 * (a : ℂ)).im < 0 ∧
      0 < Real.sqrt 3 * (z + 2 * (a : ℂ)).re - (z + 2 * (a : ℂ)).im
    rw [hRe, hImag]
    exact hj.2

end WP.Analysis.PainleveKapaevSaddleActual
