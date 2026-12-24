import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformBridgeTwoGapLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformRadialTwoAnchorLaw

/-! Match the actual rotated two-anchor bridge zigzag with the genuine radial readout. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev ν : Measure TwoAnchorRootCoordinates :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)

/-- The actual original bridge zigzag with one independent uniform interior time and a
distinguished time zero, then rotated at the lower of its two true interval minima. -/
def originalUniformRotatedBridgeZigzag (f : TwoAnchorRootCoordinates → ℝ≥0∞) : ℝ≥0∞ :=
  let g (p : TwoAnchorRootCoordinates) :=
    twoAnchorFirstGapSupport.indicator (f ∘ twoAnchorRotateFirst) p +
      twoAnchorSecondGapSupport.indicator (f ∘ twoAnchorRotateSecond) p
  ∫⁻ r in Ioo (0 : ℝ) 1,
    let s := r.toNNReal
    let t := (1 - r).toNNReal
    ∫⁻ p, g p ∂(ordinaryScalarBridgeMeasure (s + t) 0 0).map
      (ordinaryScalarBridgeTwoBlockMinimum s t)

/-- The actual radial zigzag at two ordered uniform times. In positive first and second
gap coordinates the pair of uniform times has density two. -/
def originalUniformRadialZigzag (f : TwoAnchorRootCoordinates → ℝ≥0∞) : ℝ≥0∞ :=
  2 * ∫⁻ a in Ioo (0 : ℝ) 1, ∫⁻ b in Ioo 0 (1 - a), ∫⁻ B,
    f (readPinnedContourTwoAnchors a.toNNReal b.toNNReal (1 - a - b).toNNReal B)
      ∂radialWienerCoordinatesLaw

private def density (p : TwoAnchorRootCoordinates) : ℝ≥0∞ :=
  4 * ENNReal.ofReal (contourGapDensity 1 (twoAnchorExcursionGapSum p))

private theorem measurable_density : Measurable density := by
  unfold density contourGapDensity gaussianPDFReal twoAnchorExcursionGapSum
  fun_prop

private theorem simplexDensity_on_support (p : TwoAnchorRootCoordinates)
    (hp : p ∈ twoAnchorExcursionGapSupport) :
    contourGapTimeSimplex 1 [p.1, p.1 + p.2.1 - 2 * p.2.2, p.2.1] = density p := by
  obtain ⟨hMin, hUpper⟩ := hp
  obtain ⟨hx, hy⟩ := lt_min_iff.mp hUpper
  have h1 : 0 < p.1 := hMin.trans hx
  have h2 : 0 < p.1 + p.2.1 - 2 * p.2.2 := by linarith only [hx, hy]
  have h3 : 0 < p.2.1 := hMin.trans hy
  rw [contourGapTimeSimplex_eq 1 zero_lt_one _ (by simp) (by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.sum_cons,
    List.sum_nil, add_zero, Real.toNNReal_one, density]
  congr 1
  · norm_num
  · unfold twoAnchorExcursionGapSum
    congr 1
    ring

/-- The two actual uniform-sampled zigzags agree after putting the bridge's minimum first.
The equality keeps both ordered heights and the inter-anchor minimum. -/
theorem original_uniformTwoAnchorZigzag_eq (f : TwoAnchorRootCoordinates → ℝ≥0∞)
    (hf : Measurable f) :
    originalUniformRotatedBridgeZigzag f = originalUniformRadialZigzag f := by
  let γ := gaussianPDF 0 1 0
  let c := (radialPinningHeat 1 0)⁻¹
  let H := (∫⁻ p in twoAnchorExcursionGapSupport, density p * f p ∂ν)
  have hγne : γ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 0 one_ne_zero)).ne'
  have hγfinite : γ ≠ ∞ := ENNReal.ofReal_ne_top
  have hHeat : radialPinningHeat 1 0 = 2 * γ := by
    unfold radialPinningHeat γ gaussianPDF
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    norm_num
  have hHeatne : radialPinningHeat 1 0 ≠ 0 := by rw [hHeat]; exact mul_ne_zero (by norm_num) hγne
  have hHeatfinite : radialPinningHeat 1 0 ≠ ∞ := ENNReal.ofReal_ne_top
  have hBridge : γ * originalUniformRotatedBridgeZigzag f = H := by
    unfold originalUniformRotatedBridgeZigzag
    rw [← lintegral_const_mul' _ _ hγfinite]
    exact original_uniformBridgeTwoGap_rotate_lintegral f hf
  have hRadial : originalUniformRadialZigzag f = 2 * (c * H) := by
    unfold originalUniformRadialZigzag
    rw [original_uniformRadialTwoAnchor_lintegral f hf]
    congr 1
    calc
      _ = ∫⁻ p in twoAnchorExcursionGapSupport, c * (density p * f p) ∂ν := by
        apply setLIntegral_congr_fun measurableSet_twoAnchorExcursionGapSupport
        intro p hp
        change c * contourGapTimeSimplex 1 [p.1, p.1 + p.2.1 - 2 * p.2.2, p.2.1] * f p = _
        rw [simplexDensity_on_support p hp, mul_assoc]
      _ = _ := lintegral_const_mul c (measurable_density.mul hf)
  have hWeighted : γ * originalUniformRotatedBridgeZigzag f =
      γ * originalUniformRadialZigzag f := by
    rw [hBridge, hRadial, ← mul_assoc, mul_comm γ 2, ← hHeat, ← mul_assoc]
    unfold c
    rw [ENNReal.mul_inv_cancel hHeatne hHeatfinite, one_mul]
  have hCancel (v : ℝ≥0∞) : γ⁻¹ * (γ * v) = v := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hγne hγfinite, one_mul]
  exact (hCancel _).symm.trans ((congrArg (γ⁻¹ * ·) hWeighted).trans (hCancel _))

end WP.V5.Brownian.MeasuredReroot
