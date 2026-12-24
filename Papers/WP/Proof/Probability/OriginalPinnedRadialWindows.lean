import Papers.WP.Proof.Probability.OriginalPinnedRadialPrefix

/-! The positive bridge in the actual finite three-coordinate pinned
radius with the full left window and a compact right window prior to
the final pinning time. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw

abbrev RadialWindowTriplet (s t u : ℝ≥0) :=
  C(Iic s,ℝ) × (ℝ × (C(Iic t,ℝ) × C(Iic u,ℝ)))

/-- Observe earlier, middle and later compact lifetime windows, and retain
the actual height at the end of the middle window. -/
def compactRadialWindowTriplet (s t u : ℝ≥0) (g : C(Iic (s+t+u),ℝ)) :
    RadialWindowTriplet s t u :=
  let p := restrictRadialPrefix (s+t) u g
  (restrictRadialPrefix s t p,p ⟨s+t,mem_Iic.mpr le_rfl⟩,
    compactRadialGap s t p,compactRadialGap (s+t) u g)

theorem measurable_compactRadialWindowTriplet (s t u : ℝ≥0) :
    Measurable (compactRadialWindowTriplet s t u) := by
  let p := restrictRadialPrefix (s+t) u
  have hp : Measurable p := (continuous_restrictRadialPrefix (s+t) u).measurable
  have h1 := (continuous_restrictRadialPrefix s t).measurable.comp hp
  have h2 := (ContinuousMap.measurable_eval (⟨s+t,mem_Iic.mpr le_rfl⟩ : Iic (s+t))).comp hp
  have h3 := (measurable_compactRadialGap s t).comp hp
  have h4 := measurable_compactRadialGap (s+t) u
  exact h1.prodMk (h2.prodMk (h3.prodMk h4))

/-- The actual radial continuation from a prescribed starting height. -/
def radialWindowContinuation (u : ℝ≥0) (p : ℝ × Ω) : C(Iic u,ℝ) :=
  wienerPast u (shiftedRadialWiener (radialWienerStartOnAxis p.1) p.2)

theorem measurable_radialWindowContinuation (u : ℝ≥0) :
    Measurable (radialWindowContinuation u) := by
  let _ : CompactSpace (Iic u) := compact_wienerTime u
  apply ContinuousMap.measurable_iff_eval.mpr
  intro v
  change Measurable (fun p : ℝ × Ω =>
    ‖radialWienerStartOnAxis p.1 + originalWienerVector v.val p.2‖)
  exact ((continuous_radialWienerStartOnAxis.measurable.comp measurable_fst).add
    ((measurable_originalWienerVector v.val).comp measurable_snd)).norm

private theorem historyRadialReadout_terminal (s : ℝ≥0) (X : RadialWienerHistory s) :
    historyRadialReadout s X ⟨s,mem_Iic.mpr le_rfl⟩ = ‖radialWienerPastEndpoint 0 s X‖ := by
  rw [radialWienerPastEndpoint,zero_add]
  rfl

/-- On the original unpinned radial path the full right compact window
can be integrated with its own fresh increments after the middle
endpoint. The middle path is the positive bridge given its two heights. -/
theorem original_radialWiener_windowTriplet_lintegral (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t)
    (φ : RadialWindowTriplet s t u → ℝ≥0∞) (hφ : Measurable φ) :
    let C := standardWienerPathLaw.toMeasure.map (wienerCompactBridge t)
    let x (X : RadialWienerHistory s) := ‖radialWienerPastEndpoint 0 s X‖
    (∫⁻ B, φ (compactRadialWindowTriplet s t u (wienerPast (s+t+u) (radialWiener B))) ∂P) =
      ∫⁻ X, ∫⁻ y, (∫⁻ g, (∫⁻ B,
        φ (historyRadialReadout s X,y,attachScalarBridgeEndpoints t (x X) (y,g),
          radialWindowContinuation u (y,B)) ∂P)
        ∂ProbabilityTheory.cond C (bridgeAboveZero t (x X) y))
        ∂(killedWienerEndpoint t (x X)).withDensity (fun y => ENNReal.ofReal (y/(x X)))
        ∂P.map (fun B i => wienerPast s (B i)) := by
  intro C x
  let E (g : C(Iic (s+t),ℝ)) := g ⟨s+t,mem_Iic.mpr le_rfl⟩
  let Ψ (p : RadialWienerHistory (s+t) × C(Iic u,ℝ)) :=
    let g := historyRadialReadout (s+t) p.1
    φ (restrictRadialPrefix s t g,E g,compactRadialGap s t g,p.2)
  have hG : Measurable (fun p : RadialWienerHistory (s+t) × C(Iic u,ℝ) =>
      historyRadialReadout (s+t) p.1) := (measurable_historyRadialReadout (s+t)).comp measurable_fst
  have hE : Measurable E := ContinuousMap.measurable_eval _
  have hΨ : Measurable Ψ := hφ.comp (((continuous_restrictRadialPrefix s t).measurable.comp hG).prodMk
    ((hE.comp hG).prodMk (((measurable_compactRadialGap s t).comp hG).prodMk measurable_snd)))
  let K := RadialWienerHistory s × (ℝ × C(Iic t,ℝ))
  let f (p : K × Ω) :=
    φ (historyRadialReadout s p.1.1,p.1.2.1,p.1.2.2,radialWindowContinuation u (p.1.2.1,p.2))
  let Φ (p : K) := ∫⁻ B, f (p,B) ∂P
  have hm : Measurable (fun q : K × Ω => q.1.2.1) :=
    measurable_fst.snd.fst
  have hMeas : Measurable f := hφ.comp (((measurable_historyRadialReadout s).comp measurable_fst.fst).prodMk
    (hm.prodMk (measurable_fst.snd.snd.prodMk
      ((measurable_radialWindowContinuation u).comp (hm.prodMk measurable_snd)))))
  have hΦ : Measurable Φ := hMeas.lintegral_prod_right'
  have h1 := original_radialWiener_history_continuation_lintegral (s+t) u Ψ hΨ
  have h2 := original_radialWiener_gap_positiveBridge_lintegral s t hs ht Φ hΦ
  refine h1.trans ?_
  refine Eq.trans ?_ h2
  rw [lintegral_map]
  · apply lintegral_congr
    intro B
    apply lintegral_congr
    intro D
    change Ψ ((fun i => wienerPast (s+t) (B i)),
      radialWindowContinuation u (‖radialWienerPastEndpoint 0 (s+t) (fun i => wienerPast (s+t) (B i))‖, D)) = _
    unfold Ψ f
    rw [← historyRadialReadout_terminal]
    rfl
  · have hX : Measurable (fun X : RadialWienerHistory (s+t) => E (historyRadialReadout (s+t) X)) :=
      hE.comp (measurable_historyRadialReadout (s+t))
    have hR : Measurable (fun p : RadialWienerHistory (s+t) × Ω =>
        radialWindowContinuation u (E (historyRadialReadout (s+t) p.1),p.2)) :=
      (measurable_radialWindowContinuation u).comp ((hX.comp measurable_fst).prodMk measurable_snd)
    have h : Measurable (fun p : RadialWienerHistory (s+t) × Ω =>
        Ψ (p.1,radialWindowContinuation u (E (historyRadialReadout (s+t) p.1),p.2))) :=
      hΨ.comp (measurable_fst.prodMk hR)
    have hMeas : Measurable (fun p : RadialWienerHistory (s+t) × Ω =>
        Ψ (p.1,radialWindowContinuation u (‖radialWienerPastEndpoint 0 (s+t) p.1‖,p.2))) := by
      simpa only [E,historyRadialReadout_terminal] using h
    exact hMeas.lintegral_prod_right'
  · exact measurable_pi_iff.mpr fun i =>
      (measurable_wienerPast (s+t)).comp (measurable_pi_apply i)

/-- For the actual finite pinned excursion, the middle path remains an
ordinary positive bridge when the right window is observed up to any
strictly earlier cutoff. The terminal heat tilt depends only on this
right window's endpoint. -/
theorem original_pinnedRadial_windowTriplet_lintegral (s t u v : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hv : 0 < v)
    (φ : RadialWindowTriplet s t u → ℝ≥0∞) (hφ : Measurable φ) :
    let C := standardWienerPathLaw.toMeasure.map (wienerCompactBridge t)
    let x (X : RadialWienerHistory s) := ‖radialWienerPastEndpoint 0 s X‖
    let F (B : Ω) := restrictRadialPrefix (s+t+u) v (wienerCompactPinnedRadius (s+t+u+v) B)
    let H (z : ℝ) := (radialPinningHeat (s+t+u+v) 0)⁻¹ * radialPinningHeat v z
    (∫⁻ B, φ (compactRadialWindowTriplet s t u (F B)) ∂P) =
      ∫⁻ X, ∫⁻ y, (∫⁻ g, (∫⁻ B,
        H ((radialWindowContinuation u (y,B)) ⟨u,mem_Iic.mpr le_rfl⟩) *
        φ (historyRadialReadout s X,y,attachScalarBridgeEndpoints t (x X) (y,g),
          radialWindowContinuation u (y,B)) ∂P)
        ∂ProbabilityTheory.cond C (bridgeAboveZero t (x X) y))
        ∂(killedWienerEndpoint t (x X)).withDensity (fun y => ENNReal.ofReal (y/(x X)))
        ∂P.map (fun B i => wienerPast s (B i)) := by
  intro C x F H
  let R := compactRadialWindowTriplet s t u
  let G (B : Ω) := wienerPast (s+t+u) (radialWiener B)
  let e (g : C(Iic (s+t+u),ℝ)) := g ⟨s+t+u,mem_Iic.mpr le_rfl⟩
  let E (p : RadialWindowTriplet s t u) := p.2.2.2 ⟨u,mem_Iic.mpr le_rfl⟩
  let ψ (p : RadialWindowTriplet s t u) := H (E p) * φ p
  have hR : Measurable R := measurable_compactRadialWindowTriplet s t u
  have he : Measurable e := ContinuousMap.measurable_eval _
  have hE : Measurable E := (ContinuousMap.measurable_eval _).comp measurable_snd.snd.snd
  have hH : Measurable H := measurable_const.mul (measurable_radialPinningHeat v)
  have hψ : Measurable ψ := (hH.comp hE).mul hφ
  have hF : Measurable F := (continuous_restrictRadialPrefix (s+t+u) v).measurable.comp
    (measurable_wienerCompactPinnedRadius (s+t+u+v))
  have hG : Measurable G := (measurable_wienerPast (s+t+u)).comp measurable_radialWiener
  have hLaw := original_pinnedRadial_prefix_law (s+t+u) v
    (add_pos_of_pos_of_nonneg (add_pos hs ht) u.prop) hv
  have hLaw' : P.map F = (P.map G).withDensity (H ∘ e) := hLaw
  have h1 := original_radialWiener_windowTriplet_lintegral s t u hs ht ψ hψ
  change (∫⁻ B, (φ ∘ R) (F B) ∂P) = _
  rw [← lintegral_map (hφ.comp hR) hF, hLaw',
    lintegral_withDensity_eq_lintegral_mul _ (hH.comp he) (hφ.comp hR),
    lintegral_map ((hH.comp he).mul (hφ.comp hR)) hG]
  exact h1

end WP.Probability.Wiener
