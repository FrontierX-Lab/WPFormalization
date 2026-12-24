import Papers.WP.Proof.Probability.OriginalScalarBridgeTwoBlockMinimum
import Papers.WP.Proof.Probability.OriginalPinnedRadialPrefix

/-! Path-valued disintegration at a physical seam for the original ordinary scalar bridge. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev Path (T : ℝ≥0) := C(Iic T, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

private def lastTime (T : ℝ≥0) : Iic T := ⟨T, mem_Iic.mpr le_rfl⟩

/-- Observe the original seam height and both unaltered compact restrictions. -/
def ordinaryScalarBridgePathSplit (s t : ℝ≥0) (p : Path (s + t)) : ℝ × Path s × Path t :=
  let L := restrictRadialPrefix s t p
  (L (lastTime s), L, compactRadialGap s t p)

theorem measurable_ordinaryScalarBridgePathSplit (s t : ℝ≥0) :
    Measurable (ordinaryScalarBridgePathSplit s t) :=
  ((ContinuousMap.measurable_eval (lastTime s)).comp
    (continuous_restrictRadialPrefix s t).measurable).prodMk
      ((continuous_restrictRadialPrefix s t).measurable.prodMk (measurable_compactRadialGap s t))

private def physicalBlockPaths (s t : ℝ≥0) (x y : ℝ)
    (p : ℝ × Path s × Path t) : ℝ × Path s × Path t :=
  let z := ordinaryScalarBridgeSeamMean s t x y + p.1
  (z, attachScalarBridgeEndpoints s x (z, p.2.1),
    attachScalarBridgeEndpoints t z (y, p.2.2))

private theorem measurable_physicalBlockPaths (s t : ℝ≥0) (x y : ℝ) :
    Measurable (physicalBlockPaths s t x y) := by
  let : CompactSpace (Iic t) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Set.Icc, Set.Iic] using (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)))
  let z (p : ℝ × Path s × Path t) := ordinaryScalarBridgeSeamMean s t x y + p.1
  have hz : Measurable z := measurable_const.add measurable_fst
  have hr : Measurable (fun p : ℝ × Path s × Path t =>
      attachScalarBridgeEndpoints t (z p) (y, p.2.2)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun p : ℝ × Path s × Path t =>
      z p + ((u.val : ℝ) / (t : ℝ)) * (y - z p) + p.2.2 u)
    exact (hz.add (measurable_const.mul (measurable_const.sub hz))).add
      ((ContinuousMap.measurable_eval u).comp measurable_snd.snd)
  exact hz.prodMk
    (((measurable_attachScalarBridgeEndpoints s x).comp (hz.prodMk measurable_snd.fst)).prodMk hr)

private theorem attachedScalarBridgePathSplit (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) (p : Path (s + t)) (hTerminal : p (lastTime (s + t)) = 0) :
    ordinaryScalarBridgePathSplit s t (attachScalarBridgeEndpoints (s + t) x (y, p)) =
      physicalBlockPaths s t x y (compactBridgeTwoBlockReadout s t p) := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsum : (s : ℝ) + t ≠ 0 := (add_pos (by exact_mod_cast hs) (by exact_mod_cast ht)).ne'
  let q (u : Iic s) : Iic (s + t) := ⟨u, mem_Iic.mpr (u.2.trans le_self_add)⟩
  let r (u : Iic t) : Iic (s + t) := ⟨s + u, mem_Iic.mpr (add_le_add le_rfl u.2)⟩
  apply Prod.ext
  · rfl
  apply Prod.ext
  · ext u
    change x + ((u.val : ℝ) / ((s : ℝ) + t)) * (y - x) + p (q u) =
      x + ((u.val : ℝ) / s) *
        (ordinaryScalarBridgeSeamMean s t x y + p (q (lastTime s)) - x) +
        (p (q u) - ((u.val : ℝ) / s) * p (q (lastTime s)))
    unfold ordinaryScalarBridgeSeamMean
    field_simp [hs', hsum]
    ring
  · ext u
    let z := ordinaryScalarBridgeSeamMean s t x y + p (q (lastTime s))
    change x + (((s : ℝ) + u.val) / ((s : ℝ) + t)) * (y - x) + p (r u) =
      z + ((u.val : ℝ) / t) * (y - z) +
        (p (r u) - p (q (lastTime s)) -
          ((u.val : ℝ) / t) * (p (lastTime (s + t)) - p (q (lastTime s))))
    rw [hTerminal]
    dsimp only [z, ordinaryScalarBridgeSeamMean]
    field_simp [ht', hsum]
    ring

/-- The two genuine path restrictions of the original bridge, and its physical seam,
are obtained by reattaching the two independent original centered residuals. -/
theorem ordinaryScalarBridgePathSplit_law (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (ordinaryScalarBridgeMeasure (s + t) x y).map (ordinaryScalarBridgePathSplit s t) =
      ((gaussianReal 0 (s * t / (s + t))).prod
        ((W.map (wienerCompactBridge s)).prod (W.map (wienerCompactBridge t)))).map
        (physicalBlockPaths s t x y) := by
  let L (p : Path (s + t)) := attachScalarBridgeEndpoints (s + t) x (y, p)
  have hL : Measurable L :=
    (measurable_attachScalarBridgeEndpoints (s + t) x).comp measurable_prodMk_left
  have hA := measurable_ordinaryScalarBridgePathSplit s t
  have hB := measurable_physicalBlockPaths s t x y
  have hC := measurable_compactBridgeTwoBlockReadout s t
  unfold ordinaryScalarBridgeMeasure
  rw [Measure.map_map hA hL, ← original_compactBridge_twoBlock_law s t hs ht,
    Measure.map_map hB hC]
  apply Measure.map_congr
  have hEval : Measurable (fun p : Path (s + t) => p (lastTime (s + t))) :=
    ContinuousMap.measurable_eval _
  have hZero : ∀ᵐ p ∂W.map (wienerCompactBridge (s + t)), p (lastTime (s + t)) = 0 := by
    refine (ae_map_iff (measurable_wienerCompactBridge (s + t)).aemeasurable
      (measurableSet_eq_fun hEval measurable_const)).2 ?_
    filter_upwards with w
    have hsum : (s : ℝ) + t ≠ 0 := (add_pos (by exact_mod_cast hs) (by exact_mod_cast ht)).ne'
    simp [wienerCompactBridge, lastTime, hsum]
  exact hZero.mono (fun p h => attachedScalarBridgePathSplit s t hs ht x y p h)

/-- Conditional on its exact Gaussian seam height, both original physical blocks have their
independent ordinary scalar-bridge laws. The entire paths are available to the test. -/
theorem ordinaryScalarBridgePathSplit_lintegral (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) (f : ℝ × Path s × Path t → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (ordinaryScalarBridgePathSplit s t p) ∂ordinaryScalarBridgeMeasure (s + t) x y) =
      ∫⁻ z, ∫⁻ g, ∫⁻ h, f (z, g, h)
        ∂ordinaryScalarBridgeMeasure t z y ∂ordinaryScalarBridgeMeasure s x z
        ∂gaussianReal (ordinaryScalarBridgeSeamMean s t x y) (s * t / (s + t)) := by
  let μ := gaussianReal 0 (s * t / (s + t))
  let ν := W.map (wienerCompactBridge s)
  let ξ := W.map (wienerCompactBridge t)
  let m := ordinaryScalarBridgeSeamMean s t x y
  let read := physicalBlockPaths s t x y
  let G (z : ℝ) (p : Path s × Path t) :=
    f (z, attachScalarBridgeEndpoints s x (z, p.1), attachScalarBridgeEndpoints t z (y, p.2))
  have hRead : Measurable read := measurable_physicalBlockPaths s t x y
  have hG : Measurable (Function.uncurry G) := by
    have hInput : Measurable (fun p : ℝ × Path s × Path t => (p.1 - m, p.2)) :=
      (measurable_fst.sub measurable_const).prodMk measurable_snd
    have hEq : Function.uncurry G =
        (fun p : ℝ × Path s × Path t => f (read (p.1 - m, p.2))) := by
      funext p
      change f (p.1, attachScalarBridgeEndpoints s x (p.1, p.2.1),
        attachScalarBridgeEndpoints t p.1 (y, p.2.2)) =
        f (m + (p.1 - m), attachScalarBridgeEndpoints s x (m + (p.1 - m), p.2.1),
          attachScalarBridgeEndpoints t (m + (p.1 - m)) (y, p.2.2))
      rw [show m + (p.1 - m) = p.1 by ring]
    rw [hEq]
    exact (hf.comp hRead).comp hInput
  have hIntegral : Measurable (fun z : ℝ => ∫⁻ p, G z p ∂ν.prod ξ) :=
    hG.lintegral_prod_right'
  have hShift : Measurable (m + ·) := measurable_const.add measurable_id
  have hMean : μ.map (m + ·) = gaussianReal m (s * t / (s + t)) := by
    simpa [μ] using gaussianReal_map_const_add (μ := (0 : ℝ)) (v := s * t / (s + t)) m
  rw [← lintegral_map hf (measurable_ordinaryScalarBridgePathSplit s t),
    ordinaryScalarBridgePathSplit_law s t hs ht x y]
  change (∫⁻ p, f p ∂((μ.prod (ν.prod ξ)).map read)) = _
  have hTest : Measurable (fun p : ℝ × Path s × Path t => f (read p)) := hf.comp hRead
  rw [lintegral_map hf hRead, lintegral_prod _ hTest.aemeasurable]
  change (∫⁻ z, ∫⁻ p, G (m + z) p ∂ν.prod ξ ∂μ) = _
  rw [← lintegral_map hIntegral hShift, hMean]
  apply lintegral_congr
  intro z
  have hGz : Measurable (G z) := hG.comp measurable_prodMk_left
  rw [lintegral_prod _ hGz.aemeasurable]
  let L (g : Path s) := attachScalarBridgeEndpoints s x (z, g)
  let R (h : Path t) := attachScalarBridgeEndpoints t z (y, h)
  have hL : Measurable L :=
    (measurable_attachScalarBridgeEndpoints s x).comp measurable_prodMk_left
  have hR : Measurable R :=
    (measurable_attachScalarBridgeEndpoints t z).comp measurable_prodMk_left
  change (∫⁻ g, ∫⁻ h, f (z, L g, R h) ∂ξ ∂ν) =
    ∫⁻ g, ∫⁻ h, f (z, g, h) ∂ξ.map R ∂ν.map L
  have hSecond : Measurable (fun g : Path s => ∫⁻ h, f (z, g, h) ∂ξ.map R) :=
    (hf.comp measurable_prodMk_left).lintegral_prod_right'
  rw [lintegral_map hSecond hL]
  apply lintegral_congr
  intro g
  have hInner : Measurable (fun h : Path t => f (z, L g, h)) :=
    (hf.comp measurable_prodMk_left).comp measurable_prodMk_left
  exact (lintegral_map hInner hR).symm

end WP.Probability.Wiener
