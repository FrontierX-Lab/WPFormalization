import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootGridLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootDriftCancel

/-! The first full contour grid of the original pinned radial bridge,
with two interior anchors and the physical gap minimum between them. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

private def readRadialGridHeight (s : ℝ≥0) (X : RadialWienerHistory s) : ℝ :=
  historyRadialReadout s X ⟨s, mem_Iic.mpr le_rfl⟩

private theorem measurable_readRadialGridHeight (s : ℝ≥0) :
    Measurable (readRadialGridHeight s) :=
  (ContinuousMap.measurable_eval _).comp (measurable_historyRadialReadout s)

private theorem readRadialGridHeight_eq (s : ℝ≥0) (X : RadialWienerHistory s) :
    readRadialGridHeight s X = ‖radialWienerPastEndpoint 0 s X‖ := by
  unfold readRadialGridHeight radialWienerPastEndpoint
  rw [zero_add]
  rfl

private theorem readRadialGridHeight_law (s : ℝ≥0) (hs : 0 < s) :
    (radialWienerCoordinatesLaw.map (fun B i => wienerPast s (B i))).map
        (readRadialGridHeight s) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun y => ENNReal.ofReal (2 * y ^ 2 / (s : ℝ)) * gaussianPDF 0 s y) := by
  have hRead : Measurable (fun (B : RadialWienerCoordinates) (i : Fin 3) => wienerPast s (B i)) :=
    measurable_pi_iff.mpr fun i => (measurable_wienerPast s).comp (measurable_pi_apply i)
  rw [Measure.map_map (measurable_readRadialGridHeight s) hRead]
  have hEq : (readRadialGridHeight s ∘ fun B i => wienerPast s (B i)) =
      fun B => radialWiener B s := by
    funext B
    rw [Function.comp_apply, readRadialGridHeight_eq, radialWienerPastEndpoint, zero_add]
    rfl
  rw [hEq, original_radialWiener_entrance s hs]

private theorem measurable_contourGapDensity (T : ℝ≥0) :
    Measurable (fun x => ENNReal.ofReal (contourGapDensity T x)) := by
  unfold contourGapDensity gaussianPDFReal
  fun_prop

private theorem measurable_twoAnchorInner
    (t : ℝ≥0) (F : ℝ × (ℝ × ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun p : ℝ × ℝ => ∫⁻ m in Ioo 0 (min p.1 p.2),
      ENNReal.ofReal (contourGapDensity t (p.1 + p.2 - 2 * m)) * F (p.1, p.2, m)) := by
  let A : Set ((ℝ × ℝ) × ℝ) := {p | 0 < p.2 ∧ p.2 < min p.1.1 p.1.2}
  let G (p : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (contourGapDensity t (p.1.1 + p.1.2 - 2 * p.2)) * F (p.1.1, p.1.2, p.2)
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_fst.fst.min measurable_fst.snd))
  have hG : Measurable G :=
    ((measurable_contourGapDensity t).comp (by fun_prop)).mul
      (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hJ (p : ℝ × ℝ) :
      (∫⁻ m in Ioo 0 (min p.1 p.2), G (p, m)) = ∫⁻ m, A.indicator G (p, m) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  simp_rw [show (fun p : ℝ × ℝ => ∫⁻ m in Ioo 0 (min p.1 p.2),
      ENNReal.ofReal (contourGapDensity t (p.1 + p.2 - 2 * m)) * F (p.1, p.2, m)) =
    (fun p => ∫⁻ m, A.indicator G (p, m)) from funext hJ]
  exact (hG.indicator hA).lintegral_prod_right'

/-- The exact original two-anchor distribution, with both anchor heights
and their gap minimum measured against Lebesgue measure. The radial
height factors have canceled, leaving the three physical gap weights. -/
theorem original_pinnedRadial_twoAnchor_contourGap_lintegral (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (F : ℝ × (ℝ × ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let c := (radialPinningHeat (s + t + u) 0)⁻¹
    let B₀ (B : RadialWienerCoordinates) :=
      restrictRadialPrefix (s + t) u (wienerCompactPinnedRadius (s + t + u) B)
    (∫⁻ B, F (restrictRadialPrefix s t (B₀ B) ⟨s, mem_Iic.mpr le_rfl⟩,
        B₀ B ⟨s + t, mem_Iic.mpr le_rfl⟩, compactWienerMinimum t (compactRadialGap s t (B₀ B)))
        ∂radialWienerCoordinatesLaw) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ m in Ioo 0 (min x y),
        c * ENNReal.ofReal (contourGapDensity s x) *
          ENNReal.ofReal (contourGapDensity t (x + y - 2 * m)) *
          ENNReal.ofReal (contourGapDensity u y) * F (x, y, m) := by
  intro c B₀
  let H (y : ℝ) := c * radialPinningHeat u y
  let f (p : C(Iic s, ℝ) × (ℝ × ℝ)) := F (p.1 ⟨s, mem_Iic.mpr le_rfl⟩, p.2)
  have hf : Measurable f :=
    hF.comp (((ContinuousMap.measurable_eval _).comp measurable_fst).prodMk measurable_snd)
  let G (p : ℝ × (ℝ × ℝ)) := H p.2.1 * F p
  have hG : Measurable G :=
    ((measurable_const.mul (measurable_radialPinningHeat u)).comp measurable_snd.fst).mul hF
  let J (p : ℝ × ℝ) := ENNReal.ofReal (p.2 / p.1) *
    ∫⁻ m in Ioo 0 (min p.1 p.2),
      ENNReal.ofReal (contourGapDensity t (p.1 + p.2 - 2 * m)) * G (p.1, p.2, m)
  have hJ : Measurable J :=
    (by fun_prop : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 / p.1))).mul
      (measurable_twoAnchorInner t G hG)
  let K (x : ℝ) := ∫⁻ y in Ioi (0 : ℝ), J (x, y)
  have hK : Measurable K := hJ.lintegral_prod_right'
  have hStart : Measurable (fun x => ENNReal.ofReal (2 * x ^ 2 / (s : ℝ)) * gaussianPDF 0 s x) :=
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (2 * x ^ 2 / (s : ℝ)))).mul
      (measurable_gaussianPDF _ _)
  refine (original_pinnedRadial_gap_endpoint_minimum_lintegral s t u hs ht hu f hf).trans ?_
  let ν := radialWienerCoordinatesLaw.map (fun B i => wienerPast s (B i))
  trans ∫⁻ X, K (readRadialGridHeight s X) ∂ν
  · apply lintegral_congr
    intro X
    rw [readRadialGridHeight_eq]
    have hEnd : historyRadialReadout s X ⟨s, mem_Iic.mpr le_rfl⟩ =
        ‖radialWienerPastEndpoint 0 s X‖ := readRadialGridHeight_eq s X
    simp only [K, J, G, H, f, hEnd, c]
  rw [← lintegral_map hK (measurable_readRadialGridHeight s)]
  change (∫⁻ x, K x ∂(radialWienerCoordinatesLaw.map (fun B i => wienerPast s (B i))).map
    (readRadialGridHeight s)) = _
  rw [readRadialGridHeight_law s hs,
    lintegral_withDensity_eq_lintegral_mul _ hStart hK]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change ENNReal.ofReal (2 * x ^ 2 / (s : ℝ)) * gaussianPDF 0 s x * K x = _
  rw [radialEntranceDensity_eq_contourGapDensity s x hx]
  unfold K
  have hyMeas : Measurable (fun y => J (x, y)) := hJ.comp measurable_prodMk_left
  rw [← lintegral_const_mul _ hyMeas]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  unfold J
  have hmMeas : Measurable (fun m => ENNReal.ofReal (contourGapDensity t (x + y - 2 * m)) *
      G (x, y, m)) :=
    ((measurable_contourGapDensity t).comp (by fun_prop)).mul
      (hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  change (ENNReal.ofReal x * ENNReal.ofReal (contourGapDensity s x)) *
    (ENNReal.ofReal (y / x) * ∫⁻ m in Ioo 0 (min x y),
      ENNReal.ofReal (contourGapDensity t (x + y - 2 * m)) * G (x, y, m)) = _
  rw [← mul_assoc, ← lintegral_const_mul _ hmMeas]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro m _
  have hCancel : ENNReal.ofReal x * ENNReal.ofReal (y / x) = ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_mul (le_of_lt (show 0 < x from hx)),
      ← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt (show 0 < x from hx))]
  unfold G H
  calc
    _ = c * ENNReal.ofReal (contourGapDensity s x) *
        ENNReal.ofReal (contourGapDensity t (x + y - 2 * m)) *
        (ENNReal.ofReal x * ENNReal.ofReal (y / x) * radialPinningHeat u y) *
        F (x, y, m) := by ac_rfl
    _ = _ := by rw [hCancel, radialPinningHeat_mul_height_eq_contourGapDensity u y hy]

end WP.V5.Brownian.MeasuredReroot
