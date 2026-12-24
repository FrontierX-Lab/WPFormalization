import Papers.WP.Proof.Probability.OriginalPinnedRadialWindows
import Papers.WP.Proof.Probability.OriginalWienerPositiveBridgeKernel
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Resampling the middle lifetime path on the same actual finite three
coordinate excursion preserves its joint law with both exterior windows
up to any compact right cutoff before the final endpoint. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw
private abbrev W := standardWienerPathLaw.toMeasure

/-- The actual two endpoint heights read on the exterior windows. -/
def compactRadialWindowHeights (s t u : ℝ≥0) (p : RadialWindowTriplet s t u) : ℝ × ℝ :=
  (p.1 ⟨s,mem_Iic.mpr le_rfl⟩,p.2.1)

theorem measurable_compactRadialWindowHeights (s t u : ℝ≥0) :
    Measurable (compactRadialWindowHeights s t u) :=
  ((ContinuousMap.measurable_eval _).comp measurable_fst).prodMk measurable_snd.fst

/-- Integrate a test after replacing only the selected middle path by
the positive scalar bridge between the actual observed heights. -/
def resampleCompactRadialMiddle (s t u : ℝ≥0)
    (φ : RadialWindowTriplet s t u → ℝ≥0∞) (p : RadialWindowTriplet s t u) : ℝ≥0∞ :=
  ∫⁻ g, φ (p.1,p.2.1,g,p.2.2.2) ∂originalPositiveBridgeKernel t (compactRadialWindowHeights s t u p)

theorem measurable_resampleCompactRadialMiddle (s t u : ℝ≥0)
    (φ : RadialWindowTriplet s t u → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable (resampleCompactRadialMiddle s t u φ) := by
  let E := compactRadialWindowHeights s t u
  let κ := (originalPositiveBridgeKernel t).comap E (measurable_compactRadialWindowHeights s t u)
  let Ψ (p : RadialWindowTriplet s t u × C(Iic t,ℝ)) :=
    φ (p.1.1,p.1.2.1,p.2,p.1.2.2.2)
  have hΨ : Measurable Ψ := hφ.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd.snd)))
  change Measurable (fun p => ∫⁻ g, Ψ (p,g) ∂κ p)
  exact hΨ.lintegral_kernel_prod_right'

private theorem exact_resample_at_fixed_exterior (s t u : ℝ≥0)
    (X : RadialWienerHistory s) (y : ℝ) (R : C(Iic u,ℝ))
    (φ : RadialWindowTriplet s t u → ℝ≥0∞) (hφ : Measurable φ) (h : ℝ≥0∞) :
    let L := historyRadialReadout s X
    let x := ‖radialWienerPastEndpoint 0 s X‖
    let A := ProbabilityTheory.cond (W.map (wienerCompactBridge t)) (bridgeAboveZero t x y)
    (∫⁻ g, h * φ (L,y,attachScalarBridgeEndpoints t x (y,g),R) ∂A) =
      ∫⁻ g, h * resampleCompactRadialMiddle s t u φ
        (L,y,attachScalarBridgeEndpoints t x (y,g),R) ∂A := by
  intro L x A
  let f (b : C(Iic t,ℝ)) := h * φ (L,y,b,R)
  have hIn : Measurable (fun b : C(Iic t,ℝ) => (L,y,b,R)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hf : Measurable f := measurable_const.mul (hφ.comp hIn)
  have he : L ⟨s,mem_Iic.mpr le_rfl⟩ = x := by
    change historyRadialReadout s X ⟨s,mem_Iic.mpr le_rfl⟩ = ‖radialWienerPastEndpoint 0 s X‖
    rw [radialWienerPastEndpoint,zero_add]
    rfl
  have hEq : ∀ g, h * resampleCompactRadialMiddle s t u φ
        (L,y,attachScalarBridgeEndpoints t x (y,g),R) =
      ∫⁻ b, f b ∂originalPositiveBridgeKernel t (x,y) := by
    intro g
    unfold resampleCompactRadialMiddle compactRadialWindowHeights f
    simp only [he]
    exact (lintegral_const_mul _ (hφ.comp hIn)).symm
  simp_rw [hEq]
  exact (originalPositiveBridgeKernel_lintegral_constant t x y f hf).symm

/-- Conditional on the physical left window and the physical right
window up to the chosen earlier cutoff, the middle segment of the
same actual finite pinned excursion is the positive scalar bridge. -/
theorem original_pinnedRadial_windowMiddle_resampling (s t u v : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hv : 0 < v)
    (φ : RadialWindowTriplet s t u → ℝ≥0∞) (hφ : Measurable φ) :
    let F (B : Ω) := restrictRadialPrefix (s+t+u) v (wienerCompactPinnedRadius (s+t+u+v) B)
    (∫⁻ B, φ (compactRadialWindowTriplet s t u (F B)) ∂P) =
      ∫⁻ B, resampleCompactRadialMiddle s t u φ (compactRadialWindowTriplet s t u (F B)) ∂P := by
  intro F
  let ψ := resampleCompactRadialMiddle s t u φ
  have hψ : Measurable ψ := measurable_resampleCompactRadialMiddle s t u φ hφ
  rw [original_pinnedRadial_windowTriplet_lintegral s t u v hs ht hv φ hφ,
    original_pinnedRadial_windowTriplet_lintegral s t u v hs ht hv ψ hψ]
  apply lintegral_congr
  intro X
  apply lintegral_congr
  intro y
  let L := historyRadialReadout s X
  let x := ‖radialWienerPastEndpoint 0 s X‖
  let A := ProbabilityTheory.cond (W.map (wienerCompactBridge t)) (bridgeAboveZero t x y)
  let R (B : Ω) := radialWindowContinuation u (y,B)
  let H (B : Ω) := (radialPinningHeat (s+t+u+v) 0)⁻¹ *
    radialPinningHeat v (R B ⟨u,mem_Iic.mpr le_rfl⟩)
  let J (g : C(Iic t,ℝ)) := attachScalarBridgeEndpoints t x (y,g)
  let Q (p : C(Iic t,ℝ) × Ω) : RadialWindowTriplet s t u := (L,y,J p.1,R p.2)
  have hR : Measurable R := (measurable_radialWindowContinuation u).comp measurable_prodMk_left
  have hJ : Measurable J := (measurable_attachScalarBridgeEndpoints t x).comp measurable_prodMk_left
  have hH : Measurable H := measurable_const.mul ((measurable_radialPinningHeat v).comp
    ((ContinuousMap.measurable_eval _).comp hR))
  have hQ : Measurable Q := measurable_const.prodMk (measurable_const.prodMk
    ((hJ.comp measurable_fst).prodMk (hR.comp measurable_snd)))
  have hφ' : Measurable (fun p : C(Iic t,ℝ) × Ω => H p.2 * φ (Q p)) :=
    (hH.comp measurable_snd).mul (hφ.comp hQ)
  have hψ' : Measurable (fun p : C(Iic t,ℝ) × Ω => H p.2 * ψ (Q p)) :=
    (hH.comp measurable_snd).mul (hψ.comp hQ)
  have hSwap (f : RadialWindowTriplet s t u → ℝ≥0∞)
      (hF : Measurable (fun p : C(Iic t,ℝ) × Ω => H p.2 * f (Q p))) :
      (∫⁻ g, ∫⁻ B, H B * f (Q (g,B)) ∂P ∂A) =
        ∫⁻ B, ∫⁻ g, H B * f (Q (g,B)) ∂A ∂P :=
    lintegral_lintegral_swap hF.aemeasurable
  change (∫⁻ g, ∫⁻ B, H B * φ (Q (g,B)) ∂P ∂A) =
    ∫⁻ g, ∫⁻ B, H B * ψ (Q (g,B)) ∂P ∂A
  rw [hSwap φ hφ',hSwap ψ hψ']
  apply lintegral_congr
  intro B
  exact exact_resample_at_fixed_exterior s t u X y (R B) φ hφ (H B)

end WP.Probability.Wiener
