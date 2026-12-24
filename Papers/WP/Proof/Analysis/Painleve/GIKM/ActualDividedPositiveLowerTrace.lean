import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCauchyDensityIdentity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedTraceOffSupport
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentTraceLimits

/-! Identify the lower Cauchy trace on the original finite positive segment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Metric Set PainleveKapaevActual
open scoped Topology

/-- The model lower trace, shifted by identity, is the original lower Lax branch on the segment. -/
theorem actualDividedFiveComponent_positive_lowerTrace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (i j : Fin 2) :
    ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ,
      (1 : Mat2) i j +
        (kapaevFiveComponentBoundary h false (actualDividedFiveComponentDensity h hx hZero i j)).2 s =
      actualDividedSaddleBranch a (-6 * (a : ℂ) ^ 2) 2 (kapaevPositiveAiryTailPoint a ρ s) i j := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let f := actualDividedFiveComponentDensity h hx hZero i j
  obtain ⟨y, hy, hTrace⟩ := exists_seq_kapaevFiveComponentCauchy_positive_trace h false f
  filter_upwards [hTrace, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
    with s hsTrace hs
  let q := a * (ρ + s) - 2 * a
  let Z n := kapaevPositiveTailNormalPoint a ρ s (y n) false
  have hpoint : kapaevPositiveAiryTailPoint a ρ s = (q : ℂ) := rfl
  have hleft : a * ρ - 2 * a < q := by
    dsimp only [q]
    nlinarith only [mul_pos h.positiveScale hs.1]
  have hright : q < a := by
    dsimp only [q]
    nlinarith only [mul_pos h.positiveScale (sub_pos.mpr hs.2)]
  have hshift : 0 < q + 2 * a := by linarith only [hleft, mul_pos h.positiveScale h.positiveRadius]
  have hZ : Tendsto Z atTop (𝓝 (q : ℂ)) := by
    rw [← hpoint]
    exact (tendsto_positiveTailNormalPoint_at_zero a ρ s false).comp (hy.mono_right nhdsWithin_le_nhds)
  have him : ∀ᶠ n in atTop, (Z n).im < 0 := by
    filter_upwards [hy.eventually self_mem_nhdsWithin] with n hn
    change 0 < y n at hn
    have he : (Z n).im = -(a * y n) := by
      norm_num [Z, kapaevPositiveTailNormalPoint, kapaevPositiveTailAffinePoint, mul_im, add_im,
        sub_im]
    rw [he]
    exact neg_neg_of_pos (mul_pos h.positiveScale hn)
  have hre : ∀ᶠ n in atTop, (Z n).re < a :=
    ((continuous_re.continuousAt.tendsto).comp hZ).eventually (Iio_mem_nhds (by simpa using hright))
  let U (z : ℂ) := Real.sqrt 3 * (z.re + 2 * a) + z.im
  let L (z : ℂ) := Real.sqrt 3 * (z.re + 2 * a) - z.im
  have hU : Continuous U := by unfold U; fun_prop
  have hL : Continuous L := by unfold L; fun_prop
  have hMul := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hshift
  have hU₀ : 0 < U (q : ℂ) := by simpa [U] using hMul
  have hL₀ : 0 < L (q : ℂ) := by simpa [L] using hMul
  have hr₀ : a * ρ < ‖(q : ℂ) + 2 * (a : ℂ)‖ := by
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_pos hshift]
    linarith only [hleft]
  have hrCont : Continuous (fun z : ℂ => ‖z + 2 * (a : ℂ)‖) := by fun_prop
  have hoff : ∀ᶠ n in atTop, Z n ∈ actualDividedOffSupport a ρ := by
    filter_upwards [him, hre, (hU.continuousAt.tendsto.comp hZ).eventually (Ioi_mem_nhds hU₀),
      (hL.continuousAt.tendsto.comp hZ).eventually (Ioi_mem_nhds hL₀),
      (hrCont.continuousAt.tendsto.comp hZ).eventually (Ioi_mem_nhds hr₀)] with n hi hre hu hl hr
    refine mem_actualDividedOffSupport_of_conditions ?_ hi.ne (ne_of_gt hu) (ne_of_gt hl) (ne_of_gt hr)
    rintro ⟨t, ht⟩
    rw [← ht] at hre
    exact (not_lt_of_ge (saddleContour_re_lower h.positiveScale t)) hre
  have hBranchEvent := hZ.eventually (eventually_actualDividedPositiveSegment_eq_sides h hleft hright x)
  have hSlit : (q : ℂ) + 2 * (a : ℂ) ∈ slitPlane := by
    left
    simpa [add_re, mul_re] using hshift
  have hb := analyticAt_pi_iff.mp
    (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx 2 hSlit) i) j
  have hB : Tendsto (fun n => actualDividedSaddleBranch a x 2 (Z n) i j) atTop
      (𝓝 (actualDividedSaddleBranch a x 2 (q : ℂ) i j)) := hb.continuousAt.tendsto.comp hZ
  have hC : Tendsto (fun n => (1 : Mat2) i j + kapaevFiveComponentCauchy a ρ f (Z n)) atTop
      (𝓝 ((1 : Mat2) i j + (kapaevFiveComponentBoundary h false f).2 s)) :=
    tendsto_const_nhds.add hsTrace
  have heq : ∀ᶠ n in atTop, (1 : Mat2) i j + kapaevFiveComponentCauchy a ρ f (Z n) =
      actualDividedSaddleBranch a x 2 (Z n) i j := by
    filter_upwards [him, hoff, hBranchEvent] with n hi ho hb
    exact (eq_actualDividedCorrection_identity_add_density h hx hZero i j ho).symm.trans
      (congrArg (fun M : Mat2 => M i j) (hb.2 hi))
  rw [hpoint]
  exact tendsto_nhds_unique (hC.congr' heq) hB

end WP.Analysis.PainleveKapaevSaddleActual
