import Papers.WP.Proof.Probability.OriginalPositiveBridgeMinimum
import Papers.WP.Proof.Probability.OriginalWienerScalarTwoBlockBridge

/-! The actual minimum on each physical block of the ordinary scalar Brownian bridge. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev Path (T : ℝ≥0) := C(Iic T, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

private def firstTime (s t : ℝ≥0) (u : Iic s) : Iic (s + t) :=
  ⟨u, mem_Iic.mpr (u.2.trans (show s ≤ s + t from le_self_add))⟩

private def lastTime (s : ℝ≥0) : Iic s := ⟨s, mem_Iic.mpr le_rfl⟩

private def secondTime (s t : ℝ≥0) (u : Iic t) : Iic (s + t) :=
  ⟨s + u, mem_Iic.mpr (add_le_add le_rfl u.2)⟩

private def firstPath (s t : ℝ≥0) (p : Path (s + t)) : Path s :=
  p.comp ⟨firstTime s t, continuous_subtype_val.subtype_mk _⟩

private def secondPath (s t : ℝ≥0) (p : Path (s + t)) : Path t :=
  p.comp ⟨secondTime s t, (continuous_const.add continuous_subtype_val).subtype_mk _⟩

private theorem compactTime (T : ℝ≥0) : CompactSpace (Iic T) :=
  isCompact_iff_compactSpace.mp (by
    simpa [Set.Icc, Set.Iic] using (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)))

/-- The physical seam and both local minima of a single uncentered scalar bridge. -/
def ordinaryScalarBridgeTwoBlockMinimum (s t : ℝ≥0) (p : Path (s + t)) :
    ℝ × ℝ × ℝ :=
  (p (firstTime s t (lastTime s)), compactWienerMinimum s (firstPath s t p),
    compactWienerMinimum t (secondPath s t p))

theorem measurable_ordinaryScalarBridgeTwoBlockMinimum (s t : ℝ≥0) :
    Measurable (ordinaryScalarBridgeTwoBlockMinimum s t) := by
  let : CompactSpace (Iic s) := compactTime s
  let : CompactSpace (Iic t) := compactTime t
  have h₁ : Measurable (firstPath s t) := ContinuousMap.measurable_iff_eval.mpr
    fun u => ContinuousMap.measurable_eval (firstTime s t u)
  have h₂ : Measurable (secondPath s t) := ContinuousMap.measurable_iff_eval.mpr
    fun u => ContinuousMap.measurable_eval (secondTime s t u)
  exact (ContinuousMap.measurable_eval _).prodMk
    (((measurable_compactWienerMinimum s).comp h₁).prodMk
      ((measurable_compactWienerMinimum t).comp h₂))

/-- Mean of the physical seam of a scalar bridge with fixed endpoints. -/
def ordinaryScalarBridgeSeamMean (s t : ℝ≥0) (x y : ℝ) : ℝ :=
  x + ((s : ℝ) / (s + t)) * (y - x)

/-- Reattach the physical seam and read the actual minimum of each independent residual. -/
def ordinaryScalarBridgeTwoBlockMinimumFromResiduals (s t : ℝ≥0) (x y : ℝ)
    (p : ℝ × Path s × Path t) : ℝ × ℝ × ℝ :=
  let z := ordinaryScalarBridgeSeamMean s t x y + p.1
  (z, compactWienerMinimum s (attachScalarBridgeEndpoints s x (z, p.2.1)),
    compactWienerMinimum t (attachScalarBridgeEndpoints t z (y, p.2.2)))

private theorem measurable_ordinaryScalarBridgeTwoBlockMinimumFromResiduals (s t : ℝ≥0) (x y : ℝ) :
    Measurable (ordinaryScalarBridgeTwoBlockMinimumFromResiduals s t x y) := by
  let : CompactSpace (Iic t) := compactTime t
  have hz : Measurable (fun p : ℝ × Path s × Path t =>
      ordinaryScalarBridgeSeamMean s t x y + p.1) :=
    measurable_const.add measurable_fst
  have hr : Measurable (fun p : ℝ × Path s × Path t =>
      attachScalarBridgeEndpoints t (ordinaryScalarBridgeSeamMean s t x y + p.1) (y, p.2.2)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun p : ℝ × Path s × Path t => (ordinaryScalarBridgeSeamMean s t x y + p.1) +
      ((u.val : ℝ) / (t : ℝ)) * (y - (ordinaryScalarBridgeSeamMean s t x y + p.1)) + p.2.2 u)
    exact (hz.add (measurable_const.mul (measurable_const.sub hz))).add
      ((ContinuousMap.measurable_eval u).comp measurable_snd.snd)
  exact hz.prodMk
    (((measurable_compactWienerMinimum s).comp
      ((measurable_attachScalarBridgeEndpoints s x).comp (hz.prodMk measurable_snd.fst))).prodMk
      ((measurable_compactWienerMinimum t).comp hr))

private theorem twoBlockMinimum_readout (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) (p : Path (s + t))
    (hterminal : p (lastTime (s + t)) = 0) :
    ordinaryScalarBridgeTwoBlockMinimum s t (attachScalarBridgeEndpoints (s + t) x (y, p)) =
      ordinaryScalarBridgeTwoBlockMinimumFromResiduals s t x y
        (compactBridgeTwoBlockReadout s t p) := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsum : (s : ℝ) + t ≠ 0 := (add_pos (by exact_mod_cast hs) (by exact_mod_cast ht)).ne'
  apply Prod.ext
  · rfl
  apply Prod.ext
  · apply congrArg (compactWienerMinimum s)
    ext u
    change x + ((u.val : ℝ) / ((s : ℝ) + t)) * (y - x) + p (firstTime s t u) =
      x + ((u.val : ℝ) / s) *
        (ordinaryScalarBridgeSeamMean s t x y + p (firstTime s t (lastTime s)) - x) +
        (p (firstTime s t u) - ((u.val : ℝ) / s) * p (firstTime s t (lastTime s)))
    unfold ordinaryScalarBridgeSeamMean
    field_simp [hs', hsum]
    ring
  · apply congrArg (compactWienerMinimum t)
    ext u
    let z := ordinaryScalarBridgeSeamMean s t x y + p (firstTime s t (lastTime s))
    change x + (((s : ℝ) + u.val) / ((s : ℝ) + t)) * (y - x) + p (secondTime s t u) =
      z + ((u.val : ℝ) / t) * (y - z) +
        (p (secondTime s t u) - p (firstTime s t (lastTime s)) -
          ((u.val : ℝ) / t) * (p (lastTime (s + t)) - p (firstTime s t (lastTime s))))
    rw [hterminal]
    dsimp only [z, ordinaryScalarBridgeSeamMean]
    field_simp [ht', hsum]
    ring

/-- The law of the original signed seam and two minima is obtained from the exact seam
Gaussian and two independent original bridge residuals on the physical blocks. -/
theorem ordinaryScalarBridgeTwoBlockMinimum_law (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) :
    (ordinaryScalarBridgeMeasure (s + t) x y).map (ordinaryScalarBridgeTwoBlockMinimum s t) =
      ((gaussianReal 0 (s * t / (s + t))).prod
        ((W.map (wienerCompactBridge s)).prod (W.map (wienerCompactBridge t)))).map
        (ordinaryScalarBridgeTwoBlockMinimumFromResiduals s t x y) := by
  let L (p : Path (s + t)) := attachScalarBridgeEndpoints (s + t) x (y, p)
  have hL : Measurable L :=
    (measurable_attachScalarBridgeEndpoints (s + t) x).comp measurable_prodMk_left
  have hA : Measurable (ordinaryScalarBridgeTwoBlockMinimum s t) :=
    measurable_ordinaryScalarBridgeTwoBlockMinimum s t
  have hB := measurable_ordinaryScalarBridgeTwoBlockMinimumFromResiduals s t x y
  have hC := measurable_compactBridgeTwoBlockReadout s t
  unfold ordinaryScalarBridgeMeasure
  rw [Measure.map_map hA hL, ← original_compactBridge_twoBlock_law s t hs ht,
    Measure.map_map hB hC]
  apply Measure.map_congr
  refine (ae_map_iff (μ := W) (measurable_wienerCompactBridge (s + t)).aemeasurable
    (measurableSet_eq_fun (hA.comp hL) (hB.comp hC))).2 ?_
  filter_upwards with w
  apply twoBlockMinimum_readout s t hs ht x y
  have hsum : (s : ℝ) + t ≠ 0 := (add_pos (by exact_mod_cast hs) (by exact_mod_cast ht)).ne'
  simp [wienerCompactBridge, lastTime, hsum]

/-- The exact two-segment Gaussian disintegration in physical height coordinates. -/
theorem originalScalarBridge_seam_gaussianDensity (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (x y z : ℝ) :
    gaussianPDFReal x s z * gaussianPDFReal z t y =
      gaussianPDFReal x (s + t) y *
        gaussianPDFReal (ordinaryScalarBridgeSeamMean s t x y) (s * t / (s + t)) z := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hsum : 0 < (s : ℝ) + t := add_pos hs' ht'
  have hSquare :
      -(z - x) ^ 2 / (2 * (s : ℝ)) + -(y - z) ^ 2 / (2 * (t : ℝ)) =
        -(y - x) ^ 2 / (2 * ((s : ℝ) + t)) +
        -(z - ordinaryScalarBridgeSeamMean s t x y) ^ 2 / (2 * ((s : ℝ) * t / ((s : ℝ) + t))) := by
    unfold ordinaryScalarBridgeSeamMean
    field_simp [hs'.ne', ht'.ne', hsum.ne']
    ring
  have hNorm :
      Real.sqrt (2 * Real.pi * (s : ℝ)) * Real.sqrt (2 * Real.pi * (t : ℝ)) =
        Real.sqrt (2 * Real.pi * ((s : ℝ) + t)) *
          Real.sqrt (2 * Real.pi * ((s : ℝ) * t / ((s : ℝ) + t))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hsum.ne']
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div]
  conv_lhs => rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, hNorm, hSquare]
  conv_rhs => rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv]

end WP.Probability.Wiener
