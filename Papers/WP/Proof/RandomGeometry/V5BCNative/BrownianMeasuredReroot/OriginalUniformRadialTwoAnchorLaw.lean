import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalBridgeTwoAnchorRootCoordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialTwoAnchorRerootLaw

/-! The original radial contour observed at the two ordered uniform times. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev ν : Measure TwoAnchorRootCoordinates :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)

private theorem positiveGapSupport_eq :
    twoAnchorExcursionGapSupport = contourTwoAnchorsSupport := by
  ext p
  change (0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1) ↔
    (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1)
  constructor
  · rintro ⟨h, hMin⟩
    exact ⟨h.trans (hMin.trans_le (min_le_left _ _)),
      h.trans (hMin.trans_le (min_le_right _ _)), h, hMin⟩
  · rintro ⟨_, _, h, hMin⟩
    exact ⟨h, hMin⟩

private def orderedTimeGaps : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 (1 - p.1)}

private theorem measurableSet_orderedTimeGaps : MeasurableSet orderedTimeGaps :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst)))

private theorem measurable_gapWeightPhysical :
    Measurable (fun p : (ℝ × ℝ) × TwoAnchorRootCoordinates =>
      contourTwoAnchorsGapWeight p.1.1.toNNReal p.1.2.toNNReal
        (1 - p.1.1 - p.1.2).toNNReal p.2) := by
  unfold contourTwoAnchorsGapWeight contourGapDensity gaussianPDFReal
  fun_prop

private theorem lintegral_orderedTimeGaps (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in orderedTimeGaps, F p ∂(volume : Measure ℝ).prod volume) =
      ∫⁻ a in Ioo (0 : ℝ) 1, ∫⁻ b in Ioo 0 (1 - a), F (a, b) := by
  rw [← lintegral_indicator measurableSet_orderedTimeGaps,
    lintegral_prod _ (hF.indicator measurableSet_orderedTimeGaps).aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem ha, ← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro b
    by_cases hb : b ∈ Ioo (0 : ℝ) (1 - a)
    · rw [indicator_of_mem hb, indicator_of_mem (show (a, b) ∈ orderedTimeGaps from ⟨ha, hb⟩)]
    · rw [indicator_of_notMem hb,
        indicator_of_notMem (show (a, b) ∉ orderedTimeGaps from fun h => hb h.2)]
  · rw [indicator_of_notMem ha]
    calc
      _ = ∫⁻ b : ℝ, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro b
        exact indicator_of_notMem (show (a, b) ∉ orderedTimeGaps from fun h => ha h.1) _
      _ = _ := lintegral_zero

private theorem unit_twoAnchorDensity {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) (1 - a)) (f : TwoAnchorRootCoordinates → ℝ≥0∞)
    (hf : Measurable f) :
    let s := a.toNNReal
    let t := b.toNNReal
    let u := (1 - a - b).toNNReal
    (∫⁻ B, f (readPinnedContourTwoAnchors s t u B) ∂radialWienerCoordinatesLaw) =
      ∫⁻ p in twoAnchorExcursionGapSupport, (radialPinningHeat 1 0)⁻¹ *
        contourTwoAnchorsGapWeight s t u p * f p ∂ν := by
  intro s t u
  have hs : 0 < s := Real.toNNReal_pos.2 ha.1
  have ht : 0 < t := Real.toNNReal_pos.2 hb.1
  have hu : 0 < u := Real.toNNReal_pos.2 (sub_pos.2 hb.2)
  have hTotal : s + t + u = 1 := by
    apply NNReal.eq
    simp [s, t, u, Real.coe_toNNReal a ha.1.le, Real.coe_toNNReal b hb.1.le,
      Real.coe_toNNReal _ (sub_nonneg.2 hb.2.le)]
  rw [original_pinnedRadial_twoAnchor_support_lintegral s t u hs ht hu f hf,
    ← positiveGapSupport_eq]
  have hHeat : radialPinningHeat (s + t + u) 0 = radialPinningHeat 1 0 :=
    congrArg (fun v => radialPinningHeat v 0) hTotal
  rw [hHeat]
  rfl

private def threeGapWeight (v : ℝ × ℝ) (p : TwoAnchorRootCoordinates) : ℝ≥0∞ :=
  contourTwoAnchorsGapWeight v.1.toNNReal v.2.toNNReal (1 - v.1 - v.2).toNNReal p

private theorem measurable_threeGapWeight (p : TwoAnchorRootCoordinates) :
    Measurable (fun v : ℝ × ℝ => threeGapWeight v p) := by
  have h : Measurable (fun v : ℝ × ℝ => (v, p)) := measurable_id.prodMk measurable_const
  have hComp := measurable_gapWeightPhysical.comp h
  exact hComp

private theorem lintegral_threeGapWeight (p : TwoAnchorRootCoordinates) :
    (∫⁻ v in orderedTimeGaps, threeGapWeight v p ∂(volume : Measure ℝ).prod volume) =
      contourGapTimeSimplex 1 [p.1, p.1 + p.2.1 - 2 * p.2.2, p.2.1] := by
  rw [lintegral_orderedTimeGaps _ (measurable_threeGapWeight p)]
  simp only [contourGapTimeSimplex]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro a _
  let A := ENNReal.ofReal (contourGapDensity a.toNNReal p.1)
  let B (b : ℝ) := ENNReal.ofReal (contourGapDensity b.toNNReal (p.1 + p.2.1 - 2 * p.2.2)) *
    ENNReal.ofReal (contourGapDensity (1 - a - b).toNNReal p.2.1)
  have hB : Measurable B := by
    unfold B contourGapDensity gaussianPDFReal
    fun_prop
  change (∫⁻ b in Ioo 0 (1 - a), threeGapWeight (a, b) p) = A * ∫⁻ b in Ioo 0 (1 - a), B b
  rw [← lintegral_const_mul _ hB]
  apply lintegral_congr
  intro b
  unfold threeGapWeight contourTwoAnchorsGapWeight A B
  rw [mul_assoc]

private theorem lintegral_weighted_threeGap (p : TwoAnchorRootCoordinates) (c f : ℝ≥0∞) :
    (∫⁻ v in orderedTimeGaps, c * threeGapWeight v p * f ∂(volume : Measure ℝ).prod volume) =
      c * contourGapTimeSimplex 1 [p.1, p.1 + p.2.1 - 2 * p.2.2, p.2.1] * f := by
  have hSec := measurable_threeGapWeight p
  have hC : Measurable (fun v : ℝ × ℝ => c * threeGapWeight v p) :=
    measurable_const.mul hSec
  rw [lintegral_mul_const f hC, lintegral_const_mul c hSec, lintegral_threeGapWeight p]

set_option maxHeartbeats 800000 in
-- Keep all three dependent temporal pieces through the two Tonelli changes.
/-- Integrate both ordered physical sample times in the actual normalized radial law.
The first and second gaps are the positive successive durations; the terminal gap is
the original remaining part of unit time. -/
theorem original_uniformRadialTwoAnchor_lintegral (f : TwoAnchorRootCoordinates → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ a in Ioo (0 : ℝ) 1, ∫⁻ b in Ioo 0 (1 - a), ∫⁻ B,
      f (readPinnedContourTwoAnchors a.toNNReal b.toNNReal (1 - a - b).toNNReal B)
        ∂radialWienerCoordinatesLaw) =
      ∫⁻ p in twoAnchorExcursionGapSupport, (radialPinningHeat 1 0)⁻¹ *
        contourGapTimeSimplex 1 [p.1, p.1 + p.2.1 - 2 * p.2.2, p.2.1] * f p ∂ν := by
  let c := (radialPinningHeat 1 0)⁻¹
  let K (p : (ℝ × ℝ) × TwoAnchorRootCoordinates) :=
    c * contourTwoAnchorsGapWeight p.1.1.toNNReal p.1.2.toNNReal
      (1 - p.1.1 - p.1.2).toNNReal p.2 * f p.2
  have hK : Measurable K :=
    (measurable_const.mul measurable_gapWeightPhysical).mul (hf.comp measurable_snd)
  calc
    _ = ∫⁻ a in Ioo (0 : ℝ) 1, ∫⁻ b in Ioo 0 (1 - a),
        ∫⁻ p in twoAnchorExcursionGapSupport, K ((a, b), p) ∂ν := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro a ha
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro b hb
      exact unit_twoAnchorDensity ha hb f hf
    _ = ∫⁻ v in orderedTimeGaps, ∫⁻ p in twoAnchorExcursionGapSupport, K (v, p) ∂ν
          ∂(volume : Measure ℝ).prod volume := by
      symm
      exact lintegral_orderedTimeGaps _ hK.lintegral_prod_right'
    _ = ∫⁻ p in twoAnchorExcursionGapSupport, ∫⁻ v in orderedTimeGaps, K (v, p)
          ∂(volume : Measure ℝ).prod volume ∂ν :=
      lintegral_lintegral_swap hK.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_twoAnchorExcursionGapSupport
      intro p _
      exact lintegral_weighted_threeGap p c (f p)

end WP.V5.Brownian.MeasuredReroot
