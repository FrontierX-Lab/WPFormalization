import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCauchyDensityIdentity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedTraceOffSupport
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentTraceLimits

/-! Identification of the lower exterior trace on the original matching circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Complex Filter Matrix MeasureTheory Metric Set ActualAiry PainleveKapaevActual
open scoped Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

/-- Outside the matching circle the lower Cauchy trace recovers the actual outer Lax branch. -/
theorem actualDividedFiveComponent_circle_lowerTrace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (i j : Fin 2) :
    ∀ᵐ θ ∂angularMeasure, ∀ k : Fin 4,
      let p := kapaevMatchingCircle a (a * ρ) θ
      p + 2 * (a : ℂ) ∈ airyCone k →
      (1 : Mat2) i j +
        (kapaevFiveComponentBoundary h false (actualDividedFiveComponentDensity h hx hZero i j)).1.1.1 θ =
        actualDividedSaddleBranch a (-6 * (a : ℂ) ^ 2)
          (kapaevDeformedFrameIndex (spectralSector_of_airyCone k)) p i j := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let f := actualDividedFiveComponentDensity h hx hZero i j
  let R := a * ρ
  have hR : 0 < R := mul_pos h.positiveScale h.positiveRadius
  obtain ⟨r, hr, hTrace⟩ := exists_seq_kapaevFiveComponentCauchy_circle_trace h false f
  filter_upwards [hTrace, ae_kapaevMatchingCircleDisplacement_off_supportingLines hR]
    with θ hTraceθ hConditions
  let p := kapaevMatchingCircle a R θ
  let Z n := kapaevMatchingCircle a (R / r n) θ
  let u := kapaevMatchingCircleDisplacement R θ
  have hShift : p + 2 * (a : ℂ) = u := matchingCircle_shift a R θ
  obtain ⟨hi, hu, hl⟩ := hConditions
  intro k
  dsimp only
  intro hCone
  have hSlit : p + 2 * (a : ℂ) ∈ slitPlane := by rw [hShift]; exact Or.inr hi
  let m := kapaevDeformedFrameIndex (spectralSector_of_airyCone k)
  have hZ : Tendsto Z atTop (𝓝 p) :=
    (tendsto_circleNormalPoint_at_one a ρ θ false).comp (hr.mono_right nhdsWithin_le_nhds)
  have hp : p.re < a := by
    have hn := re_le_norm (p + 2 * (a : ℂ))
    have hSize : ‖p + 2 * (a : ℂ)‖ = R := by
      rw [hShift]; exact norm_kapaevMatchingCircleDisplacement hR.le θ
    rw [hSize] at hn
    have hRa : R ≤ a := by
      simpa only [R, mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
    norm_num [add_re, mul_re] at hn
    linarith only [hn, hRa, h.positiveScale]
  have hOut : ∀ᶠ n in atTop, R < ‖Z n + 2 * (a : ℂ)‖ := by
    filter_upwards [hr.eventually self_mem_nhdsWithin,
      (hr.mono_right nhdsWithin_le_nhds).eventually (Ioi_mem_nhds zero_lt_one)] with n hn hp
    change r n < 1 at hn
    change 0 < r n at hp
    rw [show Z n + 2 * (a : ℂ) = kapaevMatchingCircleDisplacement (R / r n) θ from
      matchingCircle_shift a (R / r n) θ, norm_kapaevMatchingCircleDisplacement (div_nonneg hR.le hp.le)]
    exact (lt_div_iff₀ hp).mpr (mul_lt_of_lt_one_right hR hn)
  let U (z : ℂ) := Real.sqrt 3 * (z.re + 2 * a) + z.im
  let L (z : ℂ) := Real.sqrt 3 * (z.re + 2 * a) - z.im
  have hu' : Real.sqrt 3 * (p + 2 * (a : ℂ)).re + (p + 2 * (a : ℂ)).im ≠ 0 := by
    rw [hShift]; exact hu
  have hl' : Real.sqrt 3 * (p + 2 * (a : ℂ)).re - (p + 2 * (a : ℂ)).im ≠ 0 := by
    rw [hShift]; exact hl
  have hi' : (p + 2 * (a : ℂ)).im ≠ 0 := by rw [hShift]; exact hi
  have hU₀ : U p ≠ 0 := by simpa [U, add_re, add_im, mul_re, mul_im] using hu'
  have hL₀ : L p ≠ 0 := by simpa [L, add_re, add_im, mul_re, mul_im] using hl'
  have hI₀ : p.im ≠ 0 := by simpa [add_im, mul_im] using hi'
  have hU : Continuous U := by unfold U; fun_prop
  have hL : Continuous L := by unfold L; fun_prop
  have hRe : ∀ᶠ n in atTop, (Z n).re < a :=
    (continuous_re.continuousAt.tendsto.comp hZ).eventually (Iio_mem_nhds hp)
  have hOff : ∀ᶠ n in atTop, Z n ∈ actualDividedOffSupport a ρ := by
    filter_upwards [hRe, hOut,
      (continuous_im.continuousAt.tendsto.comp hZ).eventually (eventually_ne_nhds hI₀),
      (hU.continuousAt.tendsto.comp hZ).eventually (eventually_ne_nhds hU₀),
      (hL.continuousAt.tendsto.comp hZ).eventually (eventually_ne_nhds hL₀)] with n hre hr hi hu hl
    refine mem_actualDividedOffSupport_of_conditions ?_ hi hu hl (ne_of_gt hr)
    rintro ⟨t, ht⟩
    rw [← ht] at hre
    exact (not_lt_of_ge (saddleContour_re_lower h.positiveScale t)) hre
  have hShiftContinuous : Continuous (fun z : ℂ => z + 2 * (a : ℂ)) :=
    continuous_id.add continuous_const
  have hConeZ : ∀ᶠ n in atTop, Z n + 2 * (a : ℂ) ∈ airyCone k :=
    (hShiftContinuous.continuousAt.tendsto.comp hZ).eventually ((airyCone_isOpen k).mem_nhds hCone)
  have hEq : ∀ᶠ n in atTop, (1 : Mat2) i j + kapaevFiveComponentCauchy a ρ f (Z n) =
      actualDividedSaddleBranch a x m (Z n) i j := by
    filter_upwards [hRe, hOut, hOff, hConeZ] with n hRe hOut hOff hCone
    have hMat : actualKapaevDeformedCorrection a ρ x (Z n) =
        actualDividedSaddleBranch a x m (Z n) := by
      rw [actualKapaevDeformedCorrection, actualDividedSaddleBranch,
        kapaevFiveComponentParametrix_eq_bare hOut.le,
        actualDeformedSpectralFrame_eq h.positiveScale x
          (mem_spectralSector_of_airyCone h.positiveScale hRe k hCone)]
    exact (eq_actualDividedCorrection_identity_add_density h hx hZero i j hOff).symm.trans
      (congrArg (fun M : Mat2 => M i j) hMat)
  have hBranch := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
    (actualDividedSaddleBranch_analyticAt hx m hSlit) i) j
  exact tendsto_nhds_unique ((tendsto_const_nhds.add hTraceθ).congr' hEq)
    (hBranch.continuousAt.tendsto.comp hZ)

end WP.Analysis.PainleveKapaevSaddleActual
