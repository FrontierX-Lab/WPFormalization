import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCauchyDensityIdentity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedTraceOffSupport
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentTraceLimits
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExteriorCrossings

/-! Identification of the lower trace on the entire physical saddle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Metric Set PainleveKapaevActual
open scoped Topology

/-- The saddle lower trace plus identity is the actual lower analytic branch almost everywhere. -/
theorem actualDividedFiveComponent_saddle_lowerTrace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (i j : Fin 2) :
    ∀ᵐ q : ℝ ∂volume,
      (1 : Mat2) i j +
        (kapaevFiveComponentBoundary h false (actualDividedFiveComponentDensity h hx hZero i j)).1.2 q =
      actualDividedSaddleBranch a (-6 * (a : ℂ) ^ 2)
        (if q < 0 then -1 else 2) (saddleContour a q) i j := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let f := actualDividedFiveComponentDensity h hx hZero i j
  obtain ⟨y, hy, hTrace⟩ := exists_seq_kapaevFiveComponentCauchy_saddle_trace h false f
  filter_upwards [hTrace, volume.ae_ne (0 : ℝ),
    (finite_saddle_supportingLine_parameters h.positiveScale).countable.ae_notMem volume]
    with q hTraceq hq hLine
  let p := saddleContour a q
  let Z := fun n => saddleNormalPoint a q (-(y n))
  let k : ℤ := if q < 0 then -1 else 2
  have hZ : Tendsto Z atTop (𝓝 p) :=
    (tendsto_saddleNormalPoint_at_zero a q false).comp (hy.mono_right nhdsWithin_le_nhds)
  have hNeg : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    have hC : ContinuousWithinAt (fun t : ℝ => -t) (Ioi 0) 0 :=
      continuous_neg.continuousAt.continuousWithinAt
    simpa only [neg_zero] using hC.tendsto_nhdsWithin
      (show MapsTo (fun t : ℝ => -t) (Ioi 0) (Iio 0) from
        fun t ht => (show -t < 0 from neg_lt_zero.mpr (show 0 < t from ht)))
  have hMinus : ∀ᶠ n in atTop, Z n ∈ saddleMinusSide a :=
    (hNeg.comp hy).eventually (eventually_saddleNormalPoint_sides h.positiveScale q).2
  have hIm : p.im ≠ 0 := by
    intro he
    apply hq
    apply (saddleContour_im_strictAnti h.positiveScale).injective
    change (saddleContour a q).im = (saddleContour a 0).im
    rw [show (saddleContour a q).im = 0 from he, saddleContour_zero, ofReal_im]
  let U (z : ℂ) := Real.sqrt 3 * (z.re + 2 * a) + z.im
  let L (z : ℂ) := Real.sqrt 3 * (z.re + 2 * a) - z.im
  have hU : Continuous U := by unfold U; fun_prop
  have hL : Continuous L := by unfold L; fun_prop
  change ¬ (U p = 0 ∨ L p = 0) at hLine
  have hRad : a * ρ < ‖p + 2 * (a : ℂ)‖ := by
    have hr := re_le_norm (p + 2 * (a : ℂ))
    have hp := saddleContour_re_lower h.positiveScale q
    have hρ := mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
    simp [add_re, mul_re] at hr
    linarith only [hr, hp, hρ, h.positiveScale]
  have hNorm : Continuous (fun z : ℂ => ‖z + 2 * (a : ℂ)‖) := by fun_prop
  have hOff : ∀ᶠ n in atTop, Z n ∈ actualDividedOffSupport a ρ := by
    filter_upwards [hMinus,
      ((continuous_im.continuousAt.tendsto).comp hZ).eventually (eventually_ne_nhds hIm),
      (hU.continuousAt.tendsto.comp hZ).eventually (eventually_ne_nhds (fun he => hLine (Or.inl he))),
      (hL.continuousAt.tendsto.comp hZ).eventually (eventually_ne_nhds (fun he => hLine (Or.inr he))),
      (hNorm.continuousAt.tendsto.comp hZ).eventually (Ioi_mem_nhds hRad)] with n hm hi hu hl hr
    refine mem_actualDividedOffSupport_of_conditions ?_ hi hu hl (ne_of_gt hr)
    exact saddleMinusSide_off a hm
  have hSides := hZ.eventually (eventually_actualDividedSaddleBranch_eq_sides h x hq)
  have hEq : ∀ᶠ n in atTop, (1 : Mat2) i j + kapaevFiveComponentCauchy a ρ f (Z n) =
      actualDividedSaddleBranch a x k (Z n) i j := by
    filter_upwards [hOff, hSides, hMinus] with n ho hs hm
    exact (eq_actualDividedCorrection_identity_add_density h hx hZero i j ho).symm.trans
      (congrArg (fun M : Mat2 => M i j) (hs.2 hm))
  have hA := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
    (actualDividedSaddleBranch_analyticAt hx k (saddleContour_shift_slit h.positiveScale q)) i) j
  exact tendsto_nhds_unique ((tendsto_const_nhds.add hTraceq).congr' hEq)
    (hA.continuousAt.tendsto.comp hZ)

end WP.Analysis.PainleveKapaevSaddleActual
