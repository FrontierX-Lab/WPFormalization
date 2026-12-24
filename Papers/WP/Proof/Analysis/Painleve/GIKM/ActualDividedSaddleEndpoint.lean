import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedContourReconstruction
import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalCurvedCauchyEndpointDensity

/-! The two analytic halves of the literal saddle have a removable-growth
bound at their common finite junction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Metric Set PainleveKapaevActual PainleveCauchyActual
open scoped Interval Topology

set_option maxHeartbeats 950000 in
/-- The full original saddle Cauchy integral grows slower than a pole at its finite junction. -/
theorem tendsto_mul_actualDividedSaddleCauchy_at_junction {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (i j : Fin 2) :
    Tendsto (fun z : ℂ => (z - (a : ℂ)) * actualDividedSaddleCauchy a x i j z)
      (𝓝[actualDividedOffSupport a ρ] (a : ℂ)) (𝓝 0) := by
  classical
  let p := saddleContour a 0
  let φ := saddleContourHolomorphic a
  let k := deriv φ 0
  let U := actualDividedOffSupport a ρ
  let g (q : ℝ) := saddleContourDeriv a q * actualDividedSaddleAdditiveJump a x i j q
  let A (e : Bool) (z : ℂ) :=
    actualDividedSaddleBranch a x 0 z i j -
      actualDividedSaddleBranch a x (if e then 2 else -1) z i j
  have ha := h.positiveScale
  have hp : p = (a : ℂ) := saddleContour_zero a
  have hPhi0 : φ 0 = p := saddleContourHolomorphic_real a 0
  have hφ : AnalyticAt ℂ φ 0 := saddleContourHolomorphic_analyticAt a 0
  have hφm := saddleContourHolomorphic_measurable a
  have hk : k ≠ 0 := by
    change deriv (saddleContourHolomorphic a) ((0 : ℝ) : ℂ) ≠ 0
    rw [deriv_saddleContourHolomorphic]
    exact saddleContourDeriv_ne_zero ha 0
  have hA (e : Bool) : AnalyticAt ℂ (A e) p := by
    have hS := saddleContour_shift_slit ha 0
    exact (analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx 0 hS) i) j).sub
      (analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx _ hS) i) j)
  obtain ⟨R, hR, hAP⟩ := eventually_nhds_iff_ball.mp
    ((hA false).eventually_analyticAt.and (hA true).eventually_analyticAt)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  let f (e : Bool) := (ball p R).piecewise (A e) (fun _ => 0)
  have hAE (e : Bool) (z : ℂ) (hz : z ∈ ball p R) : AnalyticAt ℂ (A e) z := by
    cases e
    · exact (hAP z hz).1
    · exact (hAP z hz).2
  have hf (e : Bool) : AnalyticOnNhd ℂ (f e) (ball p R) := by
    intro z hz
    apply (hAE e z hz).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with v hv
    exact (piecewise_eq_of_mem _ _ _ hv).symm
  have hfM (e : Bool) : Measurable (f e) := by
    have hCont : ContinuousOn (A e) (ball p R) :=
      fun z hz => (hAE e z hz).continuousAt.continuousWithinAt
    exact hCont.measurable_piecewise continuous_const.continuousOn measurableSet_ball
  obtain ⟨δ, hδ, hδA, hδCut⟩ := exists_ball_dslope_div_mem_slitPlane hφ hk
  have hNear : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) δ ∧ φ w ∈ ball p r := by
    have hBall : ball p r ∈ 𝓝 (φ 0) := by rw [hPhi0]; exact ball_mem_nhds p hr
    have hNearBall : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) δ := ball_mem_nhds _ hδ
    exact hNearBall.and (hφ.continuousAt.tendsto.eventually hBall)
  obtain ⟨d, hd, hSmall⟩ := eventually_nhds_iff_ball.mp hNear
  let s := d / 2
  have hs : 0 < s := half_pos hd
  have hSmallReal (t : ℝ) (ht : t ∈ Icc (-s) s) :
      (t : ℂ) ∈ ball (0 : ℂ) δ ∧ φ (t : ℂ) ∈ ball p r := by
    apply hSmall
    rw [mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨lt_of_lt_of_le (by dsimp [s]; linarith only [hd]) ht.1,
      ht.2.trans_lt (half_lt_self hd)⟩
  let L (w : ℂ) := ∫ t in -s..0, deriv φ (t : ℂ) * f false (φ (t : ℂ)) / (φ (t : ℂ) - φ w)
  let R' (w : ℂ) := ∫ t in 0..s, deriv φ (t : ℂ) * f true (φ (t : ℂ)) / (φ (t : ℂ) - φ w)
  have hArcL (t : ℝ) (ht : t ∈ [[-s, 0]]) :
      (t : ℂ) ∈ ball (0 : ℂ) δ ∧ φ (t : ℂ) ∈ ball p r := by
    rw [uIcc_of_le (neg_nonpos.mpr hs.le)] at ht
    exact hSmallReal t ⟨ht.1, ht.2.trans hs.le⟩
  have hArcR (t : ℝ) (ht : t ∈ [[0, s]]) :
      (t : ℂ) ∈ ball (0 : ℂ) δ ∧ φ (t : ℂ) ∈ ball p r := by
    rw [uIcc_of_le hs.le] at ht
    exact hSmallReal t ⟨(neg_nonpos.mpr hs.le).trans ht.1, ht.2⟩
  have hz0 := (hSmall _ (mem_ball_self hd)).1
  have hL : Tendsto (fun w : ℂ => w * L w) (𝓝[{w : ℂ | w.im ≠ 0}] 0) (𝓝 0) := by
    simpa only [L, ofReal_zero, sub_zero] using
      tendsto_mul_localCurvedActualCauchy_endpoint isOpen_ball hδA.differentiableOn hφm
        (neg_lt_zero.mpr hs) (Or.inr (rfl : (0 : ℝ) = 0))
        (fun t ht => (hArcL t ht).1) (fun t ht => (hArcL t ht).2) hrR
        (hfM false) (hf false)
        (slitPlane_ne_zero (hδCut _ (hArcL _ left_mem_uIcc).1 _ hz0))
        (slitPlane_ne_zero (hδCut _ (hArcL _ right_mem_uIcc).1 _ hz0))
        (by
          filter_upwards [ball_mem_nhds (0 : ℂ) hd] with w hw
          exact fun t ht => hδCut _ (hSmall w hw).1 _ (hArcL t ht).1)
  have hR' : Tendsto (fun w : ℂ => w * R' w) (𝓝[{w : ℂ | w.im ≠ 0}] 0) (𝓝 0) := by
    simpa only [R', ofReal_zero, sub_zero] using
      tendsto_mul_localCurvedActualCauchy_endpoint isOpen_ball hδA.differentiableOn hφm
        hs (Or.inl (rfl : (0 : ℝ) = 0))
        (fun t ht => (hArcR t ht).1) (fun t ht => (hArcR t ht).2) hrR
        (hfM true) (hf true)
        (slitPlane_ne_zero (hδCut _ (hArcR _ left_mem_uIcc).1 _ hz0))
        (slitPlane_ne_zero (hδCut _ (hArcR _ right_mem_uIcc).1 _ hz0))
        (by
          filter_upwards [ball_mem_nhds (0 : ℂ) hd] with w hw
          exact fun t ht => hδCut _ (hSmall w hw).1 _ (hArcR t ht).1)
  obtain ⟨ψ, hψ, hInv, hRec⟩ := exists_saddleContourHolomorphic_inverse ha 0
  have hψp : ψ p = 0 := by
    have hEq := hInv.eq_of_nhds
    change ψ (φ 0) = 0 at hEq
    rwa [hPhi0] at hEq
  have hψT : Tendsto ψ (𝓝[U] p) (𝓝 0) := by
    have h := hψ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := U))
    rwa [hψp] at h
  have hψS : Tendsto ψ (𝓝[U] p) (𝓝[{w : ℂ | w.im ≠ 0}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hψT, ?_⟩
    have hEq : ∀ᶠ z in 𝓝 p, φ (ψ z) = z := hRec
    filter_upwards [hEq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzU
    intro he
    have hReal : ((ψ z).re : ℂ) = ψ z := Complex.ext (by simp) (by simp [he])
    exact actualDividedOffSupport_off_saddle hzU ⟨(ψ z).re, by
      rw [← saddleContourHolomorphic_real, hReal]
      exact hz⟩
  let T := saddleContour a '' (Ioo (-s) s)ᶜ
  let C := offContourCauchyIntegral (volume.restrict (Ioo (-s) s)ᶜ) (saddleContour a) g
  have hG : Integrable g := actual_divided_saddle_oriented_jump_integrable ha hx hZero i j
  have hT : IsClosed T := (saddleContour_isProperMap ha).isClosedMap _ isOpen_Ioo.isClosed_compl
  have hNot : p ∉ T := by
    rintro ⟨t, ht, he⟩
    have ht0 : t = 0 := (saddleContour_injective ha) he
    subst t
    exact ht ⟨neg_lt_zero.mpr hs, hs⟩
  have hSupport : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-s) s)ᶜ), saddleContour a t ∈ T := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo.compl] with t ht
    exact ⟨t, ht, rfl⟩
  have hC : AnalyticAt ℂ C p := offContourCauchyIntegral_analytic
    (saddleContour_continuous a).measurable (hG.mono_measure Measure.restrict_le_self) hT hSupport
    p hNot
  have hChordC : ContinuousAt (dslope φ 0) 0 :=
    continuousAt_dslope_same.mpr hφ.differentiableAt
  have hChord := hChordC.tendsto.comp hψT
  have hLoc := (hChord.mul ((hL.add hR').comp hψS))
  simp only [add_zero, mul_zero] at hLoc
  have hC0 : Tendsto (fun z : ℂ => (z - p) * C z) (𝓝[U] p) (𝓝 0) := by
    have hI : Tendsto (fun z : ℂ => z) (𝓝 p) (𝓝 p) := tendsto_id
    simpa only [sub_self, zero_mul] using
      ((hI.sub_const p).mul hC.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := U))
  have hFull := (hLoc.add hC0).const_mul cauchyFactor⁻¹
  simp only [add_zero, mul_zero] at hFull
  rw [← hp]
  apply hFull.congr'
  have hEq : ∀ᶠ z in 𝓝 p, φ (ψ z) = z := hRec
  filter_upwards [hEq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzU
  have hD : dslope φ 0 (ψ z) * ψ z = z - p := calc
    _ = (ψ z - 0) • dslope φ 0 (ψ z) := by rw [sub_zero, smul_eq_mul, mul_comm]
    _ = _ := by rw [sub_smul_dslope, hz, hPhi0]
  have hDen := integrable_cauchy_saddle_oriented ha hG (actualDividedOffSupport_off_saddle hzU)
  have hCut := integral_add_compl (measurableSet_Ioo (a := -s) (b := s)) hDen
  change (∫ t in Ioo (-s) s, g t / (saddleContour a t - z)) + C z =
    ∫ t, g t / (saddleContour a t - z) at hCut
  have hSplit : L (ψ z) + R' (ψ z) = ∫ t in Ioo (-s) s, g t / (saddleContour a t - z) := by
    have hInt : ∀ u v : ℝ, IntervalIntegrable (fun t => g t / (saddleContour a t - z)) volume u v :=
      fun _ _ => hDen.intervalIntegrable
    have hL' : L (ψ z) = ∫ t in -s..0, g t / (saddleContour a t - z) := by
      dsimp only [L]
      rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hs.le),
        intervalIntegral.integral_of_le (neg_nonpos.mpr hs.le)]
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hB := ball_subset_ball hrR.le (hArcL t
        (uIcc_of_le (neg_nonpos.mpr hs.le) ▸ Ioo_subset_Icc_self ht)).2
      change saddleContourHolomorphic a (t : ℂ) ∈ ball p R at hB
      rw [saddleContourHolomorphic_real] at hB
      simp only [hz, f, piecewise_eq_of_mem _ _ _ hB, φ, saddleContourHolomorphic_real,
        deriv_saddleContourHolomorphic, A, Bool.false_eq_true, ↓reduceIte, g,
        actualDividedSaddleAdditiveJump, ite_eq_left ht.2]
    have hR'' : R' (ψ z) = ∫ t in 0..s, g t / (saddleContour a t - z) := by
      dsimp only [R']
      rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hB := ball_subset_ball hrR.le (hArcR t
        (uIcc_of_le hs.le ▸ Ioo_subset_Icc_self ht)).2
      change saddleContourHolomorphic a (t : ℂ) ∈ ball p R at hB
      rw [saddleContourHolomorphic_real] at hB
      simp only [hz, f, piecewise_eq_of_mem _ _ _ hB, φ, saddleContourHolomorphic_real,
        deriv_saddleContourHolomorphic, A, ↓reduceIte, g, actualDividedSaddleAdditiveJump,
        ite_eq_right ht.1.not_gt]
    rw [hL', hR'', intervalIntegral.integral_add_adjacent_intervals (hInt _ _) (hInt _ _),
      intervalIntegral.integral_of_le ((neg_nonpos.mpr hs.le).trans hs.le),
      integral_Ioc_eq_integral_Ioo]
  change cauchyFactor⁻¹ * (dslope φ 0 (ψ z) *
      (ψ z * L (ψ z) + ψ z * R' (ψ z)) + (z - p) * C z) = _
  rw [← mul_add, ← mul_assoc, hD, hSplit, ← mul_add, hCut]
  unfold actualDividedSaddleCauchy offContourCauchyIntegral
  dsimp only [g]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
