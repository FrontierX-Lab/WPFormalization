import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSmallNormReconstruction
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleSpectralRaySides
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualReflectedStokesPair

/-! The reflected reference ray lies in the same physical outer component. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Metric Set PainleveKapaevActual PainleveInfinityActual
open PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology ComplexConjugate

/-- The literal common off-support domain is invariant under reflection. -/
theorem conj_mem_actualDividedOffSupport {a ρ : ℝ} {z : ℂ}
    (hz : z ∈ actualDividedOffSupport a ρ) : conj z ∈ actualDividedOffSupport a ρ := by
  rintro ((((hS | hR) | hU) | hL) | hC)
  · obtain ⟨q, hq⟩ := hS
    apply hz
    left; left; left; left
    exact ⟨-q, by rw [saddleContour_conj, hq, conj_conj]⟩
  · apply hz
    left; left; left; right
    change (conj z).im = 0 at hR
    change z.im = 0
    simpa only [conj_im, neg_eq_zero] using hR
  · apply hz
    left; right
    change Real.sqrt 3 * ((conj z).re + 2 * a) + (conj z).im = 0 at hU
    change Real.sqrt 3 * (z.re + 2 * a) - z.im = 0
    simpa only [conj_re, conj_im, sub_eq_add_neg] using hU
  · apply hz
    left; left; right
    change Real.sqrt 3 * ((conj z).re + 2 * a) - (conj z).im = 0 at hL
    change Real.sqrt 3 * (z.re + 2 * a) + z.im = 0
    simpa only [conj_re, conj_im, sub_neg_eq_add] using hL
  · apply hz
    right
    rw [mem_sphere, dist_eq_norm] at hC ⊢
    have he : conj (z - (-2 * (a : ℂ))) = conj z - (-2 * (a : ℂ)) := by
      simp only [map_sub, map_neg, map_mul, map_ofNat, conj_ofReal]
    rwa [← he, norm_conj] at hC

private lemma reflectedReferenceRay_eq (r : ℝ) :
    spectralConeRay r (-(Real.pi / 5)) = conj (spectralConeRay r (Real.pi / 5)) := by
  rw [spectralConeRay, spectralConeRay, map_mul, conj_ofReal, ← exp_conj, map_mul,
    conj_I, conj_ofReal, ofReal_neg, neg_mul, mul_neg]

private theorem originalCyclicFrames_zero_eq {x : ℂ} (z : ℂ) :
    actualCyclicUpperFrame 0 x z = actualEntireMatrix 0 x z ∧
      actualCyclicLowerFrame 0 x z = actualLowerEntireMatrix 0 x z := by
  have hD : kapaevRotationFrame 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kapaevRotationFrame, kapaevRotation, Matrix.one_apply]
  have hJ : kapaevEigenvectorRotation 0 = 1 := by
    rcases kapaevEigenvectorRotation_cases 0 with h | h
    · exact h.2
    · rw [kapaevPhaseSign_eq, zpow_zero] at h
      norm_num at h
  simp [actualCyclicUpperFrame, actualCyclicLowerFrame, rotateActualEntireFrame, hD, hJ,
    kapaevRotation, kapaevQuarterRotation, kapaevSpectralAngle]

/-- When the first jump is the identity, both original frames read the same entire solution. -/
theorem actualEntireMatrix_zero_eq_original_lower {x : ℂ}
    (hZero : actualCyclicStokesJump 0 x = 1) (z : ℂ) :
    actualEntireMatrix 0 x z = actualLowerEntireMatrix 0 x z := by
  have h := actualCyclicUpperFrame_eq_lower_mul_jump 0 x z
  rw [(originalCyclicFrames_zero_eq z).1, (originalCyclicFrames_zero_eq z).2, hZero, mul_one] at h
  exact h

/-- The actual divided first member is read on both sides of the original reference direction. -/
theorem eventually_actualKapaevDeformedCorrection_reflectedReferenceRay {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (x : ℂ) : ∀ᶠ r : ℝ in atTop,
    let z := spectralConeRay r (-(Real.pi / 5))
    z ∈ actualDividedOffSupport a ρ ∧
      actualKapaevDeformedCorrection a ρ x z * kapaevFiveComponentBareFrame a z =
        upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix 0 x z := by
  let b := ‖2 * (a : ℂ)‖
  have hRad := mul_pos h.positiveScale h.positiveRadius
  filter_upwards [eventually_actualDividedReferenceRay_off_support h,
    eventually_referenceRay_mem_saddlePlusSide h.positiveScale,
    eventually_gt_atTop (a * ρ + b)] with r hOff hSide hr
  let z := spectralConeRay r (-(Real.pi / 5))
  have hzOff : z ∈ actualDividedOffSupport a ρ := by
    change spectralConeRay r (-(Real.pi / 5)) ∈ _
    rw [reflectedReferenceRay_eq]
    exact conj_mem_actualDividedOffSupport hOff
  have hzSide : z ∈ saddlePlusSide a := spectralRay_neg_mem_saddlePlusSide_iff.mpr hSide
  have hFrame := actualDeformedSpectralFrame_eq h.positiveScale x (j := 0) hzSide
  change actualDeformedSpectralFrame a x z = actualCyclicUpperFrame 0 x z at hFrame
  rw [(originalCyclicFrames_zero_eq z).1] at hFrame
  have hr₀ : 0 ≤ r := (add_nonneg hRad.le (norm_nonneg _)).trans hr.le
  have hBound : r ≤ ‖z + 2 * (a : ℂ)‖ + b := calc
    _ = ‖z‖ := (spectralConeRay_norm hr₀ _).symm
    _ = ‖(z + 2 * (a : ℂ)) + -(2 * (a : ℂ))‖ := by congr 1; ring
    _ ≤ _ := by simpa only [norm_neg, b] using norm_add_le (z + 2 * (a : ℂ)) (-(2 * (a : ℂ)))
  have hOut : a * ρ ≤ ‖z + 2 * (a : ℂ)‖ := by linarith only [hr, hBound]
  have hProd := actualKapaevDeformedCorrection_mul_parametrix h x
    (actualDividedOffSupport_off_spectral hzOff)
  rw [kapaevFiveComponentParametrix_eq_bare hOut, hFrame] at hProd
  exact ⟨hzOff, hProd⟩

end WP.Analysis.PainleveKapaevSaddleActual
