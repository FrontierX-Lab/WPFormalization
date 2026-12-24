import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialTwoAnchorDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourTwoAnchorRotation

/-! The original pinned radial law on two contour anchors is invariant
under the exact cyclic change of the three physical gap durations. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

/-- The two interior anchor heights and the true compact gap minimum on
the original pinned radial path of duration s + t + u. -/
def readPinnedContourTwoAnchors (s t u : ℝ≥0) (B : RadialWienerCoordinates) : ℝ × (ℝ × ℝ) :=
  let g := restrictRadialPrefix (s + t) u (wienerCompactPinnedRadius (s + t + u) B)
  (restrictRadialPrefix s t g ⟨s, mem_Iic.mpr le_rfl⟩,
    g ⟨s + t, mem_Iic.mpr le_rfl⟩, compactWienerMinimum t (compactRadialGap s t g))

theorem measurable_readPinnedContourTwoAnchors (s t u : ℝ≥0) :
    Measurable (readPinnedContourTwoAnchors s t u) := by
  have hg := (continuous_restrictRadialPrefix (s + t) u).measurable.comp
    (measurable_wienerCompactPinnedRadius (s + t + u))
  exact ((ContinuousMap.measurable_eval _).comp
    ((continuous_restrictRadialPrefix s t).measurable.comp hg)).prodMk
      (((ContinuousMap.measurable_eval _).comp hg).prodMk
        ((measurable_compactWienerMinimum t).comp ((measurable_compactRadialGap s t).comp hg)))

private theorem lintegral_contourTwoAnchorsSupport (F : ℝ × (ℝ × ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ p in contourTwoAnchorsSupport, F p) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ∫⁻ m in Ioo 0 (min x y), F (x, y, m) := by
  let S := contourTwoAnchorsSupport
  have hS : MeasurableSet S := measurableSet_contourTwoAnchorsSupport
  have hA := hF.indicator hS
  change (∫⁻ p in S, F p) = _
  rw [← lintegral_indicator hS]
  change (∫⁻ p, S.indicator F p ∂(volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) = _
  rw [lintegral_prod _ hA.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro x
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi 0 from hx)]
    have hB : Measurable (fun p : ℝ × ℝ => S.indicator F (x, p)) :=
      hA.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ p, S.indicator F (x, p) ∂(volume : Measure ℝ).prod (volume : Measure ℝ)) = _
    rw [lintegral_prod _ hB.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi 0 from hy), ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro m
      have h : (x, y, m) ∈ S ↔ m ∈ Ioo 0 (min x y) :=
        ⟨fun hp => hp.2.2, fun hm => ⟨hx, hy, hm.1, hm.2⟩⟩
      by_cases hm : m ∈ Ioo 0 (min x y)
      · rw [indicator_of_mem hm, indicator_of_mem (h.mpr hm)]
      · rw [indicator_of_notMem hm, indicator_of_notMem (h.not.mpr hm)]
    · rw [indicator_of_notMem (show y ∉ Ioi 0 from hy)]
      have h : (fun m => S.indicator F (x, y, m)) = 0 := by
        funext m
        exact indicator_of_notMem (fun hp : (x, y, m) ∈ S => hy hp.2.1) _
      rw [h]
      exact lintegral_zero
  · rw [indicator_of_notMem (show x ∉ Ioi 0 from hx)]
    have h : (fun p : ℝ × ℝ => S.indicator F (x, p)) = 0 := by
      funext p
      exact indicator_of_notMem (fun hp : (x, p) ∈ S => hx hp.1) _
    rw [h]
    exact lintegral_zero

private theorem measurePreserving_rotateContourTwoAnchorsSupport :
    MeasurePreserving rotateContourTwoAnchors (volume.restrict contourTwoAnchorsSupport)
      (volume.restrict contourTwoAnchorsSupport) := by
  have hPre : rotateContourTwoAnchors ⁻¹' contourTwoAnchorsSupport = contourTwoAnchorsSupport :=
    Set.ext fun p => rotateContourTwoAnchors_mem_support_iff p
  have h := Measure.restrict_map (μ := volume) measurePreserving_rotateContourTwoAnchors.measurable
    measurableSet_contourTwoAnchorsSupport
  rw [hPre, measurePreserving_rotateContourTwoAnchors.map_eq] at h
  exact ⟨measurePreserving_rotateContourTwoAnchors.measurable, h.symm⟩

private theorem measurable_twoAnchorWeight (s t u : ℝ≥0) :
    Measurable (contourTwoAnchorsGapWeight s t u) := by
  unfold contourTwoAnchorsGapWeight contourGapDensity gaussianPDFReal
  fun_prop

/-- The exact two-anchor observable of the original pinned radial
bridge is transported by the same cyclic variable change as its density. -/
theorem original_pinnedRadial_twoAnchor_rotate_law (s t u : ℝ≥0) (hs : 0 < s)
    (ht : 0 < t) (hu : 0 < u) :
    radialWienerCoordinatesLaw.map (rotateContourTwoAnchors ∘ readPinnedContourTwoAnchors s t u) =
      radialWienerCoordinatesLaw.map (readPinnedContourTwoAnchors t u s) := by
  let W (a b c : ℝ≥0) (p : ℝ × (ℝ × ℝ)) :=
    (radialPinningHeat (a + b + c) 0)⁻¹ * contourTwoAnchorsGapWeight a b c p
  have hW (a b c : ℝ≥0) : Measurable (W a b c) :=
    measurable_const.mul (measurable_twoAnchorWeight a b c)
  have hVal (a b c : ℝ≥0) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (F : ℝ × (ℝ × ℝ) → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ B, F (readPinnedContourTwoAnchors a b c B) ∂radialWienerCoordinatesLaw) =
        ∫⁻ p in contourTwoAnchorsSupport, W a b c p * F p := by
    rw [lintegral_contourTwoAnchorsSupport (fun p => W a b c p * F p) ((hW a b c).mul hF)]
    simpa only [readPinnedContourTwoAnchors, W, contourTwoAnchorsGapWeight, mul_assoc] using
      original_pinnedRadial_twoAnchor_contourGap_lintegral a b c ha hb hc F hF
  ext U hU
  let F : ℝ × (ℝ × ℝ) → ℝ≥0∞ := U.indicator 1
  have hF : Measurable F := measurable_one.indicator hU
  let R := rotateContourTwoAnchors
  have hR : Measurable R := measurePreserving_rotateContourTwoAnchors.measurable
  have hLeft := hF.comp hR
  have hSTU : s + t + u = t + u + s := by ac_rfl
  have hWeights (p : ℝ × (ℝ × ℝ)) : W s t u p = W t u s (R p) := by
    unfold W R
    rw [hSTU, contourTwoAnchorsGapWeight_rotate]
  have hInt :
      (∫⁻ B, F ((R ∘ readPinnedContourTwoAnchors s t u) B) ∂radialWienerCoordinatesLaw) =
        ∫⁻ B, F (readPinnedContourTwoAnchors t u s B) ∂radialWienerCoordinatesLaw := by
    calc
      _ = ∫⁻ p in contourTwoAnchorsSupport, W s t u p * F (R p) :=
        hVal s t u hs ht hu (F ∘ R) hLeft
      _ = ∫⁻ p in contourTwoAnchorsSupport, W t u s (R p) * F (R p) :=
        lintegral_congr fun p => by rw [hWeights p]
      _ = ∫⁻ p in contourTwoAnchorsSupport, W t u s p * F p :=
        measurePreserving_rotateContourTwoAnchorsSupport.lintegral_comp ((hW t u s).mul hF)
      _ = _ := (hVal t u s ht hu hs F hF).symm
  rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU,
    lintegral_map hF (hR.comp (measurable_readPinnedContourTwoAnchors s t u)),
    lintegral_map hF (measurable_readPinnedContourTwoAnchors t u s)]
  exact hInt

/-- The original pinned radial two-anchor observable has the physical three-factor density
on its actual positive height-and-minimum support. -/
theorem original_pinnedRadial_twoAnchor_support_lintegral (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ B, f (readPinnedContourTwoAnchors s t u B) ∂radialWienerCoordinatesLaw) =
      ∫⁻ p in contourTwoAnchorsSupport,
        (radialPinningHeat (s + t + u) 0)⁻¹ * contourTwoAnchorsGapWeight s t u p * f p := by
  let g (p : ℝ × ℝ × ℝ) := (radialPinningHeat (s + t + u) 0)⁻¹ *
    contourTwoAnchorsGapWeight s t u p * f p
  have hg : Measurable g :=
    (measurable_const.mul (measurable_twoAnchorWeight s t u)).mul hf
  rw [lintegral_contourTwoAnchorsSupport g hg]
  simpa only [readPinnedContourTwoAnchors, g, contourTwoAnchorsGapWeight, mul_assoc] using
    original_pinnedRadial_twoAnchor_contourGap_lintegral s t u hs ht hu f hf

end WP.V5.Brownian.MeasuredReroot
