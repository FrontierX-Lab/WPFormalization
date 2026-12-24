import Papers.WP.Proof.Probability.OriginalPinnedRadialWindowCutoffs
import Papers.WP.Proof.Probability.OriginalWienerPinnedRadialScaling
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The actual finite CLG excursion has the exact middle positive
bridge conditional law on its complete outside windows. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BoundedContinuousFunction

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw

private def replaceObservedRadialMiddle (s t u : ℝ≥0)
    (p : RadialWindowTriplet s t u × C(Iic t,ℝ)) : RadialWindowTriplet s t u :=
  (p.1.1,p.1.2.1,p.2,p.1.2.2.2)

private theorem measurable_replaceObservedRadialMiddle (s t u : ℝ≥0) :
    Measurable (replaceObservedRadialMiddle s t u) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    (measurable_snd.prodMk measurable_fst.snd.snd.snd))

/-- Keep the two observed exterior lifetime windows and draw the
middle lifetime from their ordinary positive bridge kernel. -/
def finiteRadialWindowResampledLaw (s t u : ℝ≥0) (μ : Measure (RadialWindowTriplet s t u)) :
    Measure (RadialWindowTriplet s t u) :=
  let κ := (originalPositiveBridgeKernel t).comap (compactRadialWindowHeights s t u)
    (measurable_compactRadialWindowHeights s t u)
  (μ ⊗ₘ κ).map (replaceObservedRadialMiddle s t u)

theorem finiteRadialWindowResampledLaw_lintegral (s t u : ℝ≥0)
    (μ : Measure (RadialWindowTriplet s t u)) [SFinite μ]
    (φ : RadialWindowTriplet s t u → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ p, φ p ∂finiteRadialWindowResampledLaw s t u μ) =
      ∫⁻ p, resampleCompactRadialMiddle s t u φ p ∂μ := by
  have hm := measurable_replaceObservedRadialMiddle s t u
  unfold finiteRadialWindowResampledLaw
  rw [lintegral_map hφ hm]
  exact Measure.lintegral_compProd (hφ.comp hm)

instance isFiniteMeasure_finiteRadialWindowResampledLaw (s t u : ℝ≥0)
    (μ : Measure (RadialWindowTriplet s t u)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (finiteRadialWindowResampledLaw s t u μ) := by
  unfold finiteRadialWindowResampledLaw
  infer_instance

/-- The entire compact pinned radial bridge has an exact conditional
middle bridge law given its two complete physical exterior windows. -/
theorem original_pinnedRadial_windowMiddle_resampling_full_law (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) :
    let F (B : Ω) := radialWindowTripletOnPath s t u (pinnedRadialWiener (s+t+u) B)
    let μ := P.map F
    μ = finiteRadialWindowResampledLaw s t u μ := by
  intro F μ
  let _ : CompactSpace (Iic s) := compact_wienerTime s
  let _ : CompactSpace (Iic t) := compact_wienerTime t
  let _ : CompactSpace (Iic u) := compact_wienerTime u
  have hF : Measurable F := (measurable_radialWindowTripletOnPath s t u).comp
    (measurable_pinnedRadialWiener (s+t+u))
  let _ : IsFiniteMeasure μ := by unfold μ; infer_instance
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro φ
  let Φ (p : RadialWindowTriplet s t u) := (φ p : ℝ≥0∞)
  have hΦ : Measurable Φ := (ENNReal.continuous_coe.comp φ.continuous).measurable
  have hR := measurable_resampleCompactRadialMiddle s t u Φ hΦ
  change (∫⁻ p, Φ p ∂μ) = ∫⁻ p, Φ p ∂finiteRadialWindowResampledLaw s t u μ
  rw [finiteRadialWindowResampledLaw_lintegral s t u μ Φ hΦ]
  change (∫⁻ p, Φ p ∂P.map F) = ∫⁻ p, resampleCompactRadialMiddle s t u Φ p ∂P.map F
  rw [lintegral_map hΦ hF,lintegral_map hR hF]
  exact original_pinnedRadial_windowMiddle_resampling_full_continuous s t u hs ht hu φ

private theorem radialWindowTripletOnPath_eq_compact (s t u : ℝ≥0) (B : Ω) :
    radialWindowTripletOnPath s t u (pinnedRadialWiener (s+t+u) B) =
      compactRadialWindowTriplet s t u (wienerCompactPinnedRadius (s+t+u) B) := by
  rw [← wienerPast_pinnedRadialWiener]
  rfl

/-- The actual finite CLG radial excursion, at its exact lifetime and
amplitude scales, has the joint positive-bridge resampling law for
both complete exterior windows of its continuous physical lifetime. -/
theorem original_scaledExcursion_middle_positiveBridge (Λ : ℝ) (hΛ : 0 < Λ)
    (s t u : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (hT : s+t+u = (Λ^4).toNNReal) :
    let μ := (scaledExcursionRadialBridgeLaw Λ).toMeasure.map (fun e =>
      compactRadialWindowTriplet s t u (compactRadialLifetime (s+t+u) e))
    μ = finiteRadialWindowResampledLaw s t u μ := by
  intro μ
  have hPin {T : ℝ≥0} (h : T = (Λ^4).toNNReal) :
      P.map (wienerCompactPinnedRadius T) =
        (scaledExcursionRadialBridgeLaw Λ).toMeasure.map (compactRadialLifetime T) := by
    subst T
    exact original_pinnedRadius_scaledExcursion_law Λ hΛ
  have hTriplet := measurable_compactRadialWindowTriplet s t u
  have hPath : (fun B : Ω => radialWindowTripletOnPath s t u (pinnedRadialWiener (s+t+u) B)) =
      compactRadialWindowTriplet s t u ∘ wienerCompactPinnedRadius (s+t+u) := by
    funext B
    exact radialWindowTripletOnPath_eq_compact s t u B
  have h := original_pinnedRadial_windowMiddle_resampling_full_law s t u hs ht hu
  change P.map (fun B : Ω => radialWindowTripletOnPath s t u (pinnedRadialWiener (s+t+u) B)) =
    finiteRadialWindowResampledLaw s t u
      (P.map (fun B : Ω => radialWindowTripletOnPath s t u (pinnedRadialWiener (s+t+u) B))) at h
  rw [hPath,← Measure.map_map hTriplet (measurable_wienerCompactPinnedRadius (s+t+u)),hPin hT,
    Measure.map_map hTriplet (measurable_compactRadialLifetime (s+t+u))] at h
  exact h

end WP.Probability.Wiener
