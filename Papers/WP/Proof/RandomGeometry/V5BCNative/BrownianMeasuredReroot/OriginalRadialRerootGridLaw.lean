import Papers.WP.Proof.Probability.OriginalPinnedRadialPrefix
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootGapDensity
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! The physical gap minimum on the original radial Wiener process, with
both the endpoint and the gap minimum integrated against Lebesgue measure. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

/-- The actual killed radial transition and the actual conditional
bridge give the joint endpoint/minimum density in one physical gap. -/
theorem originalPositiveBridgeKernel_radialGap_lintegral (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ) (hx : 0 < x) (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y, (∫⁻ m, F (y, compactWienerMinimum T m) ∂originalPositiveBridgeKernel T (x, y))
        ∂(killedWienerEndpoint T x).withDensity (fun y => ENNReal.ofReal (y / x))) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y / x) *
        ∫⁻ m in Ioo 0 (min x y),
          ENNReal.ofReal (contourGapDensity T (x + y - 2 * m)) * F (y, m) := by
  let G (p : (ℝ × ℝ) × C(Iic T, ℝ)) := F (p.1.2, compactWienerMinimum T p.2)
  have hG : Measurable G := hF.comp (measurable_fst.snd.prodMk
    ((measurable_compactWienerMinimum T).comp measurable_snd))
  have hSection : Measurable (fun y : ℝ =>
      ∫⁻ m, F (y, compactWienerMinimum T m) ∂originalPositiveBridgeKernel T (x, y)) :=
    (Measurable.lintegral_kernel_prod_right' (κ := originalPositiveBridgeKernel T) hG).comp
      (measurable_const.prodMk measurable_id)
  have hRatio : Measurable (fun y : ℝ => ENNReal.ofReal (y / x)) := by fun_prop
  have hKilled : Measurable (fun y => gaussianPDF x T y - gaussianPDF (-x) T y) :=
    (measurable_gaussianPDF _ _).sub (measurable_gaussianPDF _ _)
  rw [lintegral_withDensity_eq_lintegral_mul _ hRatio hSection,
    killedWienerEndpoint_eq_withDensity T hT x hx.le,
    lintegral_withDensity_eq_lintegral_mul _ hKilled (hRatio.mul hSection),
    Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume)).symm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change (gaussianPDF x T y - gaussianPDF (-x) T y) * (ENNReal.ofReal (y / x) *
      ∫⁻ m, F (y, compactWienerMinimum T m) ∂originalPositiveBridgeKernel T (x, y)) = _
  rw [mul_left_comm, originalPositiveBridgeKernel_minimum_killedGap_lintegral T hT x y hx hy
    (fun m => F (y, m)) (hF.comp (measurable_const.prodMk measurable_id))]

private theorem ae_radialGridHistory_positive (s : ℝ≥0) (hs : 0 < s) :
    ∀ᵐ X ∂radialWienerCoordinatesLaw.map (fun B i => wienerPast s (B i)),
      0 < ‖radialWienerPastEndpoint 0 s X‖ := by
  let P := radialWienerCoordinatesLaw
  let read (B : RadialWienerCoordinates) : RadialWienerHistory s :=
    fun i => wienerPast s (B i)
  let height (X : RadialWienerHistory s) := ‖radialWienerPastEndpoint 0 s X‖
  have hRead : Measurable read :=
    measurable_pi_iff.mpr fun i => (measurable_wienerPast s).comp (measurable_pi_apply i)
  have hHeight : Measurable height := by
    have h (X : RadialWienerHistory s) :
        height X = historyRadialReadout s X ⟨s, mem_Iic.mpr le_rfl⟩ := by
      unfold height radialWienerPastEndpoint
      rw [zero_add]
      rfl
    have hEval := (ContinuousMap.measurable_eval (⟨s, mem_Iic.mpr le_rfl⟩ : Iic s)).comp
      (measurable_historyRadialReadout s)
    have hEq : height = (fun g : C(Iic s, ℝ) => g ⟨s, mem_Iic.mpr le_rfl⟩) ∘
        historyRadialReadout s := funext h
    rw [hEq]
    exact hEval
  have hRadius : Measurable (fun B => radialWiener B s) :=
    (ContinuousMap.measurable_eval s).comp measurable_radialWiener
  change ∀ᵐ X ∂P.map read, 0 < height X
  refine (ae_map_iff hRead.aemeasurable (measurableSet_lt measurable_const hHeight)).mpr ?_
  have hSource : ∀ᵐ y ∂P.map (fun B => radialWiener B s), 0 < y := by
    rw [original_radialWiener_entrance s hs]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))))
  have h := ae_of_ae_map hRadius.aemeasurable hSource
  filter_upwards [h] with B hB
  unfold height radialWienerPastEndpoint read
  rw [zero_add]
  exact hB

/-- Given the actual radial Wiener history, the next physical gap has
the joint endpoint/minimum law in the original scalar coordinates. -/
theorem original_radialWiener_gap_endpoint_minimum_lintegral (s t : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (F : RadialWienerHistory s × (ℝ × ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    let x (X : RadialWienerHistory s) := ‖radialWienerPastEndpoint 0 s X‖
    (∫⁻ B, F ((fun i => wienerPast s (B i)), radialWiener B (s + t),
        compactWienerMinimum t (radialWienerGap s t B)) ∂radialWienerCoordinatesLaw) =
      ∫⁻ X, (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y / x X) *
          ∫⁻ m in Ioo 0 (min (x X) y),
            ENNReal.ofReal (contourGapDensity t (x X + y - 2 * m)) * F (X, y, m))
        ∂radialWienerCoordinatesLaw.map (fun B i => wienerPast s (B i)) := by
  intro x
  let Φ (p : RadialWienerHistory s × (ℝ × C(Iic t, ℝ))) :=
    F (p.1, p.2.1, compactWienerMinimum t p.2.2)
  have hΦ : Measurable Φ := hF.comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((measurable_compactWienerMinimum t).comp measurable_snd.snd)))
  have h := original_radialWiener_gap_positiveBridge_lintegral s t hs ht Φ hΦ
  refine h.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_radialGridHistory_positive s hs] with X hX
  let f (p : ℝ × ℝ) := F (X, p)
  have hf : Measurable f := hF.comp measurable_prodMk_left
  refine (lintegral_congr fun y => ?_).trans
    (originalPositiveBridgeKernel_radialGap_lintegral t ht (x X) hX f hf)
  exact (originalPositiveBridgeKernel_lintegral t (x X) y
    (fun m => F (X, y, compactWienerMinimum t m))
    (hf.comp (measurable_const.prodMk (measurable_compactWienerMinimum t)))).symm

/-- For the original pinned radial bridge the same physical gap density
retains the exact terminal pinning factor. The full earlier compact
history stays in every test. -/
theorem original_pinnedRadial_gap_endpoint_minimum_lintegral (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (F : C(Iic s, ℝ) × (ℝ × ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let x (X : RadialWienerHistory s) := ‖radialWienerPastEndpoint 0 s X‖
    let H (y : ℝ) := (radialPinningHeat (s + t + u) 0)⁻¹ * radialPinningHeat u y
    let B₀ (B : RadialWienerCoordinates) :=
      restrictRadialPrefix (s + t) u (wienerCompactPinnedRadius (s + t + u) B)
    (∫⁻ B, F (restrictRadialPrefix s t (B₀ B), B₀ B ⟨s + t, mem_Iic.mpr le_rfl⟩,
        compactWienerMinimum t (compactRadialGap s t (B₀ B))) ∂radialWienerCoordinatesLaw) =
      ∫⁻ X, (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y / x X) *
          ∫⁻ m in Ioo 0 (min (x X) y),
            ENNReal.ofReal (contourGapDensity t (x X + y - 2 * m)) *
              (H y * F (historyRadialReadout s X, y, m)))
        ∂radialWienerCoordinatesLaw.map (fun B i => wienerPast s (B i)) := by
  intro x H B₀
  let Φ (p : C(Iic s, ℝ) × (ℝ × C(Iic t, ℝ))) :=
    F (p.1, p.2.1, compactWienerMinimum t p.2.2)
  have hΦ : Measurable Φ := hF.comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((measurable_compactWienerMinimum t).comp measurable_snd.snd)))
  have h := original_pinnedRadial_gap_positiveBridge_lintegral s t u hs ht hu Φ hΦ
  refine h.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_radialGridHistory_positive s hs] with X hX
  let f (p : ℝ × ℝ) := H p.1 * F (historyRadialReadout s X, p)
  have hH : Measurable H := measurable_const.mul (measurable_radialPinningHeat u)
  have hf : Measurable f :=
    (hH.comp measurable_fst).mul (hF.comp measurable_prodMk_left)
  refine (lintegral_congr fun y => ?_).trans
    (originalPositiveBridgeKernel_radialGap_lintegral t ht (x X) hX f hf)
  exact (originalPositiveBridgeKernel_lintegral t (x X) y
    (fun m => f (y, compactWienerMinimum t m))
    (hf.comp (measurable_const.prodMk (measurable_compactWienerMinimum t)))).symm

end WP.V5.Brownian.MeasuredReroot
