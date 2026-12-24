import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevDeformedSpectralTraces
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentParametrix

/-! The actual Lax frame divided by the common physical parametrix away from the contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set Matrix ActualAiry PainleveKapaevActual PainleveInfinityActual
open PainleveVerticalActual PainleveSpectralConeActual
open scoped Topology Matrix.Norms.Elementwise

private lemma shift_mem_slitPlane_of_offContour {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ kapaevDeformedSpectralContour a) : z + 2 * (a : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  have hi : z.im = 0 := by simpa [Complex.add_im, Complex.mul_im] using h.2
  have hre : z.re + 2 * a ≤ 0 := by simpa [Complex.add_re, Complex.mul_re] using h.1
  exact hz (Or.inl (Or.inl (Or.inr ⟨hi, by linarith only [ha, hre]⟩)))

/-- The interior original frame lies in one straight Airy cone off the deformed rays. -/
theorem exists_airyCone_of_inside_offContour {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {z : ℂ} (hz : z ∉ kapaevDeformedSpectralContour a) (hr : ‖z + 2 * (a : ℂ)‖ < a * ρ) :
    ∃ j, z + 2 * (a : ℂ) ∈ airyCone j := by
  let u := z + 2 * (a : ℂ)
  have hRe : u.re = z.re + 2 * a := by simp [u, Complex.add_re, Complex.mul_re]
  have hIm : u.im = z.im := by simp [u, Complex.add_im, Complex.mul_im]
  rcases lt_trichotomy u.im 0 with hm | h0 | hp
  · have hn : Real.sqrt 3 * u.re - u.im ≠ 0 := by
      intro he
      exact hz (Or.inr ⟨by rw [← hIm]; exact hm.le, by
        change Real.sqrt 3 * (z.re + 2 * a) - z.im = 0
        simpa only [hRe, hIm] using he⟩)
    rcases lt_or_gt_of_ne hn with hU | hU
    · exact ⟨0, hm, hU⟩
    · exact ⟨1, hm, hU⟩
  · have hu := (re_le_norm u).trans_lt (hr.trans_le
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le))
    rw [hRe] at hu
    exact (hz (Or.inl (Or.inl (Or.inr ⟨hIm.symm.trans h0, by linarith only [hu, h.positiveScale]⟩)))).elim
  · have hn : Real.sqrt 3 * u.re + u.im ≠ 0 := by
      intro he
      exact hz (Or.inl (Or.inr ⟨by rw [← hIm]; exact hp.le, by
        change Real.sqrt 3 * (z.re + 2 * a) + z.im = 0
        simpa only [hRe, hIm] using he⟩))
    rcases lt_or_gt_of_ne hn with hU | hU
    · exact ⟨3, hp, hU⟩
    · exact ⟨2, hp, hU⟩

theorem kapaevStraightAiryExtension_det {a : ℝ} (ha : 0 < a) (j : Fin 4) {u : ℂ}
    (hu : ‖u‖ < 5 * a) : (kapaevStraightAiryExtension a j u).det = -1 := by
  have hR := (kapaevAiryCoordinate_analyticAt_disk ha hu).2.2
  have hPref : (kapaevAiryLocalPrefactor a u).det = 1 := by
    simp [kapaevAiryLocalPrefactor, Matrix.det_fin_two, hR]
  rw [kapaevStraightAiryExtension, Matrix.det_mul, hPref, one_mul, normalizedAiryRExtension,
    Matrix.det_mul, Matrix.det_mul, normalizedAirySigma_det.1, normalizedAirySigma_det.2,
    normalizedAiryExtension_det]
  norm_num

/-- The same bare or Airy model has determinant minus one on every physical component. -/
theorem kapaevFiveComponentParametrix_det_offContour {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {z : ℂ} (hz : z ∉ kapaevDeformedSpectralContour a) :
    (kapaevFiveComponentParametrix a ρ z).det = -1 := by
  by_cases hr : ‖z + 2 * (a : ℂ)‖ < a * ρ
  · obtain ⟨j, hj⟩ := exists_airyCone_of_inside_offContour h hz hr
    rw [kapaevFiveComponentParametrix_eq_straightAiry hr, kapaevStraightAiryLocalR_on_cone a j hj]
    apply kapaevStraightAiryExtension_det h.positiveScale
    refine hr.trans_le ?_
    exact mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le |>.trans (by linarith [h.positiveScale])
  · rw [kapaevFiveComponentParametrix_eq_bare (not_lt.mp hr)]
    exact kapaevFiveComponentBareFrame_det (slitPlane_ne_zero (shift_mem_slitPlane_of_offContour h.positiveScale hz))

theorem kapaevFiveComponentBareFrame_analyticAt {a : ℝ} {z : ℂ} (hz : z + 2 * (a : ℂ) ∈ slitPlane) :
    AnalyticAt ℂ (kapaevFiveComponentBareFrame a) z := by
  have hS : AnalyticAt ℂ (fun w : ℂ => w + 2 * (a : ℂ)) z := analyticAt_id.add analyticAt_const
  have hR : AnalyticAt ℂ (fun w : ℂ => branchRoot (w + 2 * (a : ℂ))) z :=
    hS.cpow analyticAt_const hz
  have hG : AnalyticAt ℂ (kapaevG a) z := by
    rw [show kapaevG a = fun w => (4 / 5 : ℂ) * branchRoot (w + 2 * a) ^ 5 -
        4 * (a : ℂ) * branchRoot (w + 2 * a) ^ 3 from funext (kapaevG_root_form a)]
    exact (analyticAt_const.mul (hR.pow 5)).sub (analyticAt_const.mul (hR.pow 3))
  apply analyticAt_mat2_mul (branchGauge_path_analytic hS hz)
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  fin_cases i <;> fin_cases j
  · exact hG.cexp
  · exact analyticAt_const
  · exact analyticAt_const
  · exact hG.neg.cexp

/-- The physical piecewise model is holomorphic away from its contour and matching circle. -/
theorem kapaevFiveComponentParametrix_analyticAt_offContour {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {z : ℂ} (hz : z ∉ kapaevDeformedSpectralContour a)
    (hc : ‖z + 2 * (a : ℂ)‖ ≠ a * ρ) : AnalyticAt ℂ (kapaevFiveComponentParametrix a ρ) z := by
  have hu : Continuous (fun w : ℂ => w + 2 * (a : ℂ)) := continuous_id.add continuous_const
  rcases lt_or_gt_of_ne hc with hi | ho
  · obtain ⟨j, hj⟩ := exists_airyCone_of_inside_offContour h hz hi
    have hNorm : ‖z + 2 * (a : ℂ)‖ < 5 * a := hi.trans_le
      ((mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le).trans (by linarith [h.positiveScale]))
    have hCoord : AnalyticAt ℂ (fun w : ℂ => w + 2 * (a : ℂ)) z := analyticAt_id.add analyticAt_const
    have hA : AnalyticAt ℂ (fun w : ℂ => kapaevStraightAiryExtension a j (w + 2 * (a : ℂ))) z :=
      (kapaevStraightAiryExtension_analyticAt h.positiveScale j hNorm).comp
        (f := fun w : ℂ => w + 2 * (a : ℂ)) hCoord
    apply hA.congr
    filter_upwards [hu.continuousAt.preimage_mem_nhds ((airyCone_isOpen j).mem_nhds hj),
      hu.norm.continuousAt.eventually_lt_const hi] with w hw hw'
    exact ((kapaevFiveComponentParametrix_eq_straightAiry hw').trans
      (kapaevStraightAiryLocalR_on_cone a j hw)).symm
  · apply (kapaevFiveComponentBareFrame_analyticAt (shift_mem_slitPlane_of_offContour h.positiveScale hz)).congr
    filter_upwards [hu.norm.continuousAt.eventually_const_lt ho] with w hw
    exact (kapaevFiveComponentParametrix_eq_bare hw.le).symm

/-- The actual Hamiltonian-sheared Lax frame, divided by the common physical model. -/
def actualKapaevDeformedCorrection (a ρ : ℝ) (x z : ℂ) : Mat2 :=
  upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * actualDeformedSpectralFrame a x z *
    (-Matrix.adjugate (kapaevFiveComponentParametrix a ρ z))

theorem actualKapaevDeformedCorrection_mul_parametrix {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (x : ℂ) {z : ℂ} (hz : z ∉ kapaevDeformedSpectralContour a) :
    actualKapaevDeformedCorrection a ρ x z * kapaevFiveComponentParametrix a ρ z =
      upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * actualDeformedSpectralFrame a x z := by
  rw [actualKapaevDeformedCorrection, mul_assoc, neg_mul, Matrix.adjugate_mul,
    kapaevFiveComponentParametrix_det_offContour h hz, neg_one_smul, neg_neg, mul_one]

/-- The actual correction is holomorphic on each open component after the physical division. -/
theorem actualKapaevDeformedCorrection_analyticAt {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {z : ℂ} (hz : z ∉ kapaevDeformedSpectralContour a)
    (hc : ‖z + 2 * (a : ℂ)‖ ≠ a * ρ) : AnalyticAt ℂ (actualKapaevDeformedCorrection a ρ x) z := by
  obtain ⟨j, hj⟩ := exists_kapaevDeformedSpectralSector_of_offContour h.positiveScale hz
  have hE : Differentiable ℂ (actualCyclicUpperFrame (kapaevDeformedFrameIndex j) x) := fun w =>
    (actualCyclicUpperFrame_hasDerivAt _ hx w).differentiableAt
  have hA : AnalyticAt ℂ (actualDeformedSpectralFrame a x) z := by
    apply (hE.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)).congr
    filter_upwards [(isOpen_kapaevDeformedSpectralSector h.positiveScale j).mem_nhds hj] with w hw
    exact (actualDeformedSpectralFrame_eq h.positiveScale x hw).symm
  exact analyticAt_mat2_mul (analyticAt_mat2_mul analyticAt_const hA)
    (analyticAt_mat2_adjugate (kapaevFiveComponentParametrix_analyticAt_offContour h hz hc)).neg

/-- The actual Hamiltonian-sheared quotient has determinant one on every open component. -/
theorem actualKapaevDeformedCorrection_det {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (x : ℂ) {z : ℂ} (hz : z ∉ kapaevDeformedSpectralContour a) :
    (actualKapaevDeformedCorrection a ρ x z).det = 1 := by
  obtain ⟨j, hj⟩ := exists_kapaevDeformedSpectralSector_of_offContour h.positiveScale hz
  have hdet := congrArg Matrix.det (actualKapaevDeformedCorrection_mul_parametrix h x hz)
  have hUpper : (upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)).det = 1 := by
    simp [upperStokes, Matrix.det_fin_two]
  rw [Matrix.det_mul, Matrix.det_mul, kapaevFiveComponentParametrix_det_offContour h hz,
    hUpper, one_mul, actualDeformedSpectralFrame_eq h.positiveScale x hj,
    (actualCyclicFrames_det _ x z).1] at hdet
  linear_combination -hdet

/-- The actual divided frame matches the literal original entire matrix on the common spectral ray. -/
theorem eventually_actualKapaevDeformedCorrection_referenceRay {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (x : ℂ) :
    ∀ᶠ r : ℝ in atTop,
      let z := spectralConeRay r (Real.pi / 5)
      actualKapaevDeformedCorrection a ρ x z * kapaevFiveComponentBareFrame a z =
        upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix 0 x z := by
  let b := ‖2 * (a : ℂ)‖
  have hRad : 0 < a * ρ := mul_pos h.positiveScale h.positiveRadius
  filter_upwards [eventually_gt_atTop (a * ρ + b),
    eventually_actualDeformedSpectralFrame_referenceRay_eq h.positiveScale x] with r hr hFrame
  let z := spectralConeRay r (Real.pi / 5)
  have hr0 : 0 ≤ r := (add_nonneg hRad.le (norm_nonneg _)).trans hr.le
  have hB : ‖z‖ ≤ ‖z + 2 * (a : ℂ)‖ + b := by
    have he : z + 2 * (a : ℂ) + (-(2 * (a : ℂ))) = z := by ring
    simpa only [he, norm_neg, b] using norm_add_le (z + 2 * (a : ℂ)) (-(2 * (a : ℂ)))
  rw [show ‖z‖ = r from spectralConeRay_norm hr0 (Real.pi / 5)] at hB
  have hOut : a * ρ < ‖z + 2 * (a : ℂ)‖ := by linarith only [hr, hB]
  have hNZ : z + 2 * (a : ℂ) ≠ 0 := norm_pos_iff.mp (hRad.trans hOut)
  change actualKapaevDeformedCorrection a ρ x z * kapaevFiveComponentBareFrame a z = _
  rw [actualKapaevDeformedCorrection, kapaevFiveComponentParametrix_eq_bare hOut.le, mul_assoc,
    neg_mul, Matrix.adjugate_mul, kapaevFiveComponentBareFrame_det hNZ, neg_one_smul,
    neg_neg, mul_one, hFrame]

end WP.Analysis.PainleveKapaevSaddleActual
