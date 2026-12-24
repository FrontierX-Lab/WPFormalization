import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformBridgeTwoGapLaw

/-! Equality of the two actual ordinary bridge minima has zero probability. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev ν : Measure TwoAnchorRootCoordinates :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)

private def equalGapMinima : Set TwoAnchorRootCoordinates :=
  {p | p.2.1 = p.2.2}

private theorem measurableSet_equalGapMinima :
    MeasurableSet equalGapMinima := measurableSet_eq_fun measurable_snd.fst measurable_snd.snd

private theorem measure_equalGapMinima : ν equalGapMinima = 0 := by
  rw [Measure.prod_apply measurableSet_equalGapMinima]
  have h (x : ℝ) : ((volume : Measure ℝ).prod volume) (Prod.mk x ⁻¹' equalGapMinima) = 0 := by
    have hm := measurableSet_equalGapMinima.preimage
      (measurable_prodMk_left : Measurable (Prod.mk x : ℝ × ℝ → ℝ × ℝ × ℝ))
    rw [Measure.prod_apply hm]
    have hn (u : ℝ) : (volume : Measure ℝ) (Prod.mk u ⁻¹' (Prod.mk x ⁻¹' equalGapMinima)) = 0 := by
      have hS : Prod.mk u ⁻¹' (Prod.mk x ⁻¹' equalGapMinima) = {u} := by
        ext v
        change (u = v) ↔ v = u
        exact eq_comm
      rw [hS, measure_singleton]
    simp_rw [hn]
    exact lintegral_zero
  simp_rw [h]
  exact lintegral_zero

/-- The two original signed minima at a genuine independent uniform split do not tie. -/
theorem original_uniformBridgeTwoGap_equalMinima_null :
    (∫⁻ r in Ioo (0 : ℝ) 1,
      let s := r.toNNReal
      let t := (1 - r).toNNReal
      ((ordinaryScalarBridgeMeasure (s + t) 0 0).map
        (ordinaryScalarBridgeTwoBlockMinimum s t)) equalGapMinima) = 0 := by
  let f : TwoAnchorRootCoordinates → ℝ≥0∞ := equalGapMinima.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_equalGapMinima
  let γ := gaussianPDF 0 1 0
  have hγne : γ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 0 one_ne_zero)).ne'
  have hγfinite : γ ≠ ∞ := ENNReal.ofReal_ne_top
  have h := original_uniformBridgeTwoGap_lintegral f hf
  have hF (r : ℝ) :
      let s := r.toNNReal
      let t := (1 - r).toNNReal
      (∫⁻ p, f p ∂(ordinaryScalarBridgeMeasure (s + t) 0 0).map
        (ordinaryScalarBridgeTwoBlockMinimum s t)) =
      ((ordinaryScalarBridgeMeasure (s + t) 0 0).map
        (ordinaryScalarBridgeTwoBlockMinimum s t)) equalGapMinima := by
    intro s t
    unfold f
    rw [lintegral_indicator measurableSet_equalGapMinima, lintegral_const,
      Measure.restrict_apply_univ, one_mul]
  simp_rw [hF] at h
  rw [lintegral_const_mul' _ _ hγfinite] at h
  have hZero : ∀ᵐ p ∂ν.restrict ordinaryBridgeTwoGapSupport, f p = 0 := by
    have hAE : ∀ᵐ p ∂ν, p ∉ equalGapMinima := ae_iff.2 (by
      rw [show {p | ¬p ∉ equalGapMinima} = equalGapMinima by ext p; simp]
      exact measure_equalGapMinima)
    have hRestr : ∀ᵐ p ∂ν.restrict ordinaryBridgeTwoGapSupport, p ∉ equalGapMinima :=
      ae_mono Measure.restrict_le_self hAE
    exact hRestr.mono (fun p hp => Set.indicator_of_notMem hp _)
  have hInt : (∫⁻ p in ordinaryBridgeTwoGapSupport,
      contourGapTimeSimplex 1 [p.1 - 2 * p.2.1, p.1 - 2 * p.2.2] * f p ∂ν) = 0 := by
    calc
      _ = ∫⁻ p in ordinaryBridgeTwoGapSupport, (0 : ℝ≥0∞) ∂ν :=
        lintegral_congr_ae (hZero.mono fun p hp => by rw [hp, mul_zero])
      _ = _ := lintegral_zero
  exact (mul_eq_zero.mp (h.trans hInt)).resolve_left hγne

end WP.V5.Brownian.MeasuredReroot
