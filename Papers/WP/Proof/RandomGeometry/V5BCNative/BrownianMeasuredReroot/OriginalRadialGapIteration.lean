import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootGridLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourTwoAnchorRotation

/-! The original radial endpoint/minimum law as an actual measurable
transition on the entire compact earlier radial path. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

/-- The physical radial gap transition with the earlier observation
left in an arbitrary measurable parameter. -/
def radialGapIntegral {A : Type*} (t : ℝ≥0) (x : A → ℝ)
    (F : A × (ℝ × ℝ) → ℝ≥0∞) (a : A) : ℝ≥0∞ :=
  ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y / x a) *
    ∫⁻ m in Ioo 0 (min (x a) y),
      ENNReal.ofReal (contourGapDensity t (x a + y - 2 * m)) * F (a, y, m)

theorem measurable_radialGapIntegral {A : Type*} [MeasurableSpace A] (t : ℝ≥0)
    (x : A → ℝ) (hx : Measurable x) (F : A × (ℝ × ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (radialGapIntegral t x F) := by
  let S : Set ((A × ℝ) × ℝ) := {p | 0 < p.2 ∧ p.2 < min (x p.1.1) p.1.2}
  let f (p : (A × ℝ) × ℝ) :=
    ENNReal.ofReal (contourGapDensity t (x p.1.1 + p.1.2 - 2 * p.2)) * F (p.1.1, p.1.2, p.2)
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((hx.comp measurable_fst.fst).min measurable_fst.snd))
  have hGap : Measurable (fun d => ENNReal.ofReal (contourGapDensity t d)) := by
    unfold contourGapDensity gaussianPDFReal
    fun_prop
  have hf : Measurable f :=
    (hGap.comp (((hx.comp measurable_fst.fst).add measurable_fst.snd).sub
      (measurable_const.mul measurable_snd))).mul
      (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hInner (p : A × ℝ) :
      (∫⁻ m in Ioo 0 (min (x p.1) p.2), f (p, m)) =
        ∫⁻ m, S.indicator f (p, m) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  let K (p : A × ℝ) := ENNReal.ofReal (p.2 / x p.1) * ∫⁻ m, S.indicator f (p, m)
  have hRatio : Measurable (fun p : A × ℝ => ENNReal.ofReal (p.2 / x p.1)) :=
    (measurable_snd.div (hx.comp measurable_fst)).ennreal_ofReal
  have hK : Measurable K := hRatio.mul ((hf.indicator hS).lintegral_prod_right')
  have hEq : radialGapIntegral t x F = fun a => ∫⁻ y in Ioi (0 : ℝ), K (a, y) := by
    funext a
    unfold radialGapIntegral
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (y / x a) * (∫⁻ m in Ioo 0 (min (x a) y), f ((a, y), m)) = K (a, y)
    exact congrArg (fun c : ℝ≥0∞ => ENNReal.ofReal (y / x a) * c) (hInner (a, y))
  rw [hEq]
  exact hK.lintegral_prod_right'

private theorem historyRadialReadout_last (s : ℝ≥0) (X : RadialWienerHistory s) :
    historyRadialReadout s X ⟨s, mem_Iic.mpr le_rfl⟩ = ‖radialWienerPastEndpoint 0 s X‖ := by
  rw [radialWienerPastEndpoint, zero_add]
  rfl

/-- Read the actual completed earlier radial path before applying the
joint endpoint/minimum transition. The outside law is still the same
original Wiener product, which permits any finite iteration. -/
theorem original_radialWiener_compactHistory_gap_lintegral (s t : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (F : C(Iic s, ℝ) × (ℝ × ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let x (g : C(Iic s, ℝ)) := g ⟨s, mem_Iic.mpr le_rfl⟩
    let w (B : RadialWienerCoordinates) := wienerPast s (radialWiener B)
    (∫⁻ B, F (w B, radialWiener B (s + t), compactWienerMinimum t (radialWienerGap s t B))
        ∂radialWienerCoordinatesLaw) =
      ∫⁻ B, radialGapIntegral t x F (w B) ∂radialWienerCoordinatesLaw := by
  intro x w
  let A (B : RadialWienerCoordinates) : RadialWienerHistory s := fun i => wienerPast s (B i)
  let read := historyRadialReadout s
  let f (p : RadialWienerHistory s × (ℝ × ℝ)) := F (read p.1, p.2)
  have hf : Measurable f :=
    hF.comp (((measurable_historyRadialReadout s).comp measurable_fst).prodMk measurable_snd)
  have hA : Measurable A :=
    measurable_pi_iff.mpr fun i => (measurable_wienerPast s).comp (measurable_pi_apply i)
  have hx : Measurable x := ContinuousMap.measurable_eval _
  have hFunctional : Measurable (radialGapIntegral t x F ∘ read) :=
    (measurable_radialGapIntegral t x hx F hF).comp (measurable_historyRadialReadout s)
  have hRead (B : RadialWienerCoordinates) : read (A B) = w B := rfl
  have h := original_radialWiener_gap_endpoint_minimum_lintegral s t hs ht f hf
  have hLeft : (∫⁻ B, f (A B, radialWiener B (s + t), compactWienerMinimum t
      (radialWienerGap s t B)) ∂radialWienerCoordinatesLaw) =
      ∫⁻ B, F (w B, radialWiener B (s + t),
        compactWienerMinimum t (radialWienerGap s t B)) ∂radialWienerCoordinatesLaw := by
    apply lintegral_congr
    intro B
    change F (read (A B), _, _) = _
    rw [hRead]
  refine hLeft.symm.trans (h.trans ?_)
  trans ∫⁻ X, radialGapIntegral t x F (read X) ∂radialWienerCoordinatesLaw.map A
  · apply lintegral_congr
    intro X
    have hHeight : x (read X) = ‖radialWienerPastEndpoint 0 s X‖ :=
      historyRadialReadout_last s X
    change _ = radialGapIntegral t x F (read X)
    unfold radialGapIntegral
    rw [hHeight]
  calc
    _ = ∫⁻ B, (radialGapIntegral t x F ∘ read) (A B) ∂radialWienerCoordinatesLaw :=
      lintegral_map hFunctional hA
    _ = _ := lintegral_congr fun B => congrArg (radialGapIntegral t x F) (hRead B)

end WP.V5.Brownian.MeasuredReroot
