import Papers.WP.Proof.Probability.OriginalScalarBridgeTwoBlockMinimum

/-! Exact physical seam disintegration of the two ordinary bridge minima. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev Path (T : ℝ≥0) := C(Iic T, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

private def readSegmentMinimum (T : ℝ≥0) (x y : ℝ) (p : Path T) : ℝ :=
  compactWienerMinimum T (attachScalarBridgeEndpoints T x (y, p))

private theorem measurable_readSegmentMinimum (T : ℝ≥0) (x y : ℝ) :
    Measurable (readSegmentMinimum T x y) :=
  (measurable_compactWienerMinimum T).comp
    ((measurable_attachScalarBridgeEndpoints T x).comp measurable_prodMk_left)

private theorem map_compactBridge_readSegmentMinimum (T : ℝ≥0) (x y : ℝ) :
    (W.map (wienerCompactBridge T)).map (readSegmentMinimum T x y) =
      (ordinaryScalarBridgeMeasure T x y).map (compactWienerMinimum T) := by
  unfold ordinaryScalarBridgeMeasure readSegmentMinimum
  have hAttach : Measurable (fun p : Path T => attachScalarBridgeEndpoints T x (y, p)) :=
    (measurable_attachScalarBridgeEndpoints T x).comp measurable_prodMk_left
  rw [Measure.map_map (measurable_compactWienerMinimum T) hAttach]
  rfl

/-- For any measurable test, conditional on the actual seam, the two block minima follow
the independent ordinary scalar bridge laws with their original physical endpoints. -/
theorem ordinaryScalarBridgeTwoBlockMinimum_lintegral (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, f q ∂(ordinaryScalarBridgeMeasure (s + t) x y).map
      (ordinaryScalarBridgeTwoBlockMinimum s t)) =
    ∫⁻ z, ∫⁻ u, ∫⁻ v, f (z, u, v)
      ∂(ordinaryScalarBridgeMeasure t z y).map (compactWienerMinimum t)
      ∂(ordinaryScalarBridgeMeasure s x z).map (compactWienerMinimum s)
      ∂gaussianReal (ordinaryScalarBridgeSeamMean s t x y) (s * t / (s + t)) := by
  let μ := gaussianReal 0 (s * t / (s + t))
  let ν := W.map (wienerCompactBridge s)
  let ξ := W.map (wienerCompactBridge t)
  let m := ordinaryScalarBridgeSeamMean s t x y
  let observe := ordinaryScalarBridgeTwoBlockMinimumFromResiduals s t x y
  have hObserve : Measurable observe := by
    let : CompactSpace (Iic t) := isCompact_iff_compactSpace.mp (by
      simpa [Set.Icc, Set.Iic] using (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)))
    have hZ : Measurable (fun q : ℝ × Path s × Path t => m + q.1) :=
      measurable_const.add measurable_fst
    have hRight : Measurable (fun q : ℝ × Path s × Path t =>
        attachScalarBridgeEndpoints t (m + q.1) (y, q.2.2)) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      change Measurable (fun q : ℝ × Path s × Path t =>
        (m + q.1) + ((u.val : ℝ) / (t : ℝ)) * (y - (m + q.1)) + q.2.2 u)
      exact (hZ.add (measurable_const.mul (measurable_const.sub hZ))).add
        ((ContinuousMap.measurable_eval u).comp measurable_snd.snd)
    exact hZ.prodMk
      (((measurable_compactWienerMinimum s).comp
        ((measurable_attachScalarBridgeEndpoints s x).comp
          (hZ.prodMk measurable_snd.fst))).prodMk
        ((measurable_compactWienerMinimum t).comp hRight))
  let F (z : ℝ) (p : Path s × Path t) :=
    f (z, readSegmentMinimum s x z p.1, readSegmentMinimum t z y p.2)
  have hFUnshifted : Measurable (fun p : ℝ × Path s × Path t => F p.1 p.2) := by
    have hInput : Measurable (fun p : ℝ × Path s × Path t => (p.1 - m, p.2)) :=
      (measurable_fst.sub measurable_const).prodMk measurable_snd
    have hEqual : (fun p : ℝ × Path s × Path t => F p.1 p.2) =
        (f ∘ observe) ∘ (fun p => (p.1 - m, p.2)) := by
      funext p
      have hz : m + (p.1 - m) = p.1 := by ring
      change f (p.1, readSegmentMinimum s x p.1 p.2.1, readSegmentMinimum t p.1 y p.2.2) =
        f (m + (p.1 - m), readSegmentMinimum s x (m + (p.1 - m)) p.2.1,
          readSegmentMinimum t (m + (p.1 - m)) y p.2.2)
      rw [hz]
    rw [hEqual]
    exact (hf.comp hObserve).comp hInput
  have hIntegral : Measurable (fun z : ℝ => ∫⁻ p, F z p ∂ν.prod ξ) :=
    hFUnshifted.lintegral_prod_right'
  have hShift : Measurable (m + ·) := measurable_const.add measurable_id
  have hMean : μ.map (m + ·) = gaussianReal m (s * t / (s + t)) := by
    simpa [μ] using gaussianReal_map_const_add (μ := (0 : ℝ)) (v := s * t / (s + t)) m
  rw [ordinaryScalarBridgeTwoBlockMinimum_law s t hs ht x y]
  change (∫⁻ q, f q ∂((μ.prod (ν.prod ξ)).map observe)) = _
  have hTest : Measurable (fun p : ℝ × Path s × Path t => f (observe p)) := hf.comp hObserve
  rw [lintegral_map hf hObserve, lintegral_prod _ hTest.aemeasurable]
  change (∫⁻ z, ∫⁻ p, F (m + z) p ∂ν.prod ξ ∂μ) = _
  rw [← lintegral_map hIntegral hShift, hMean]
  apply lintegral_congr
  intro z
  have hFz : Measurable (F z) := hFUnshifted.comp measurable_prodMk_left
  rw [lintegral_prod _ hFz.aemeasurable,
    ← map_compactBridge_readSegmentMinimum s x z,
    ← map_compactBridge_readSegmentMinimum t z y]
  have hReadL := measurable_readSegmentMinimum s x z
  have hReadR := measurable_readSegmentMinimum t z y
  have hSecond : Measurable (fun u : ℝ => ∫⁻ v, f (z, u, v) ∂ξ.map (readSegmentMinimum t z y)) :=
    (hf.comp measurable_prodMk_left).lintegral_prod_right'
  rw [lintegral_map hSecond hReadL]
  apply lintegral_congr
  intro p
  have hInner : Measurable (fun v : ℝ => f (z, readSegmentMinimum s x z p, v)) :=
    (hf.comp measurable_prodMk_left).comp measurable_prodMk_left
  exact (lintegral_map hInner hReadR).symm

end WP.Probability.Wiener
