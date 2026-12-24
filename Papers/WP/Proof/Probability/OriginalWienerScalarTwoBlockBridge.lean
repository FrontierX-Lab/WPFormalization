import Papers.WP.Proof.Probability.OriginalWienerBridgeConditioning

/-! The actual scalar Brownian bridge pieces on two consecutive physical intervals. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.V5.Brownian.TangentCoding
open scoped NNReal

namespace WP.Probability.Wiener

private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure
private abbrev Path (T : ℝ≥0) := C(Iic T, ℝ)

private def lastTime (T : ℝ≥0) : Iic T := ⟨T, mem_Iic.mpr le_rfl⟩

private def compactBridgeOnPast (T : ℝ≥0) (p : Path T) : Path T :=
  ⟨fun t => p t - ((t.val : ℝ) / (T : ℝ)) * p (lastTime T), by fun_prop⟩

private theorem compactTime (T : ℝ≥0) : CompactSpace (Iic T) :=
  isCompact_iff_compactSpace.mp (by
    simpa [Set.Icc, Set.Iic] using (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)))

private theorem measurable_compactBridgeOnPast (T : ℝ≥0) : Measurable (compactBridgeOnPast T) := by
  let : CompactSpace (Iic T) := compactTime T
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun g : Path T =>
    g t - ((t.val : ℝ) / (T : ℝ)) * g (lastTime T))
  exact (ContinuousMap.measurable_eval t).sub
    (measurable_const.mul (ContinuousMap.measurable_eval _))

private theorem compactBridgeOnPast_eq (T : ℝ≥0) (w : WienerPath) :
    compactBridgeOnPast T (wienerPast T w) = wienerCompactBridge T w := by
  ext
  rfl

/-- The endpoint and centered residual of each actual consecutive physical interval.
All four data use the same original Wiener path. -/
def twoBlockWienerBridgeReadout (s t : ℝ≥0) (w : WienerPath) :
    (ℝ × Path s) × (ℝ × Path t) :=
  ((w s, wienerCompactBridge s w), ((wienerFuture s w) t, wienerCompactBridge t (wienerFuture s w)))

/-- Cutting one original Wiener path at a deterministic physical time gives two independent
endpoint-residual pairs, each with its exact Gaussian and genuine compact bridge laws. -/
theorem original_wiener_twoBlock_terminal_bridge_law (s t : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) :
    W.map (twoBlockWienerBridgeReadout s t) =
      ((gaussianReal 0 s).prod (W.map (wienerCompactBridge s))).prod
        ((gaussianReal 0 t).prod (W.map (wienerCompactBridge t))) := by
  let L (p : Path s) := (p (lastTime s), compactBridgeOnPast s p)
  let R (g : WienerPath) := (g t, wienerCompactBridge t g)
  let F (w : WienerPath) := (wienerPast s w, wienerFuture s w)
  have hL : Measurable L :=
    (ContinuousMap.measurable_eval _).prodMk (measurable_compactBridgeOnPast s)
  have hR : Measurable R :=
    (ContinuousMap.measurable_eval _).prodMk (measurable_wienerCompactBridge t)
  have hF : Measurable F := (measurable_wienerPast s).prodMk (measurable_wienerFuture s)
  have hPastFuture : W.map F = (W.map (wienerPast s)).prod W := by
    unfold F
    rw [(indepFun_wienerPast_future s).map_prod_eq_prod_map_map
      (measurable_wienerPast s).aemeasurable (measurable_wienerFuture s).aemeasurable,
      standardWienerPathLaw_map_future]
  have hLeft : L ∘ wienerPast s = fun w => (0 + w s, wienerCompactBridge s w) := by
    funext w
    exact Prod.ext (zero_add (w s)).symm (compactBridgeOnPast_eq s w)
  have hRight : R = fun w => (0 + w t, wienerCompactBridge t w) := by
    funext w
    exact Prod.ext (zero_add (w t)).symm rfl
  have hRead : twoBlockWienerBridgeReadout s t = Prod.map L R ∘ F := by
    funext w
    exact Prod.ext (congrArg (fun g => (w s, g)) (compactBridgeOnPast_eq s w).symm) rfl
  rw [hRead, ← Measure.map_map (hL.prodMap hR) hF, hPastFuture,
    ← Measure.map_prod_map _ _ hL hR, Measure.map_map hL (measurable_wienerPast s),
    hLeft, hRight, wienerTerminal_compactBridge_law s hs 0,
    wienerTerminal_compactBridge_law t ht 0]

private def timeLeft (s t : ℝ≥0) (u : Iic s) : Iic (s + t) :=
  ⟨u, mem_Iic.mpr (u.2.trans (show s ≤ s + t from le_self_add))⟩

private def timeRight (s t : ℝ≥0) (u : Iic t) : Iic (s + t) :=
  ⟨s + u, mem_Iic.mpr (add_le_add le_rfl u.2)⟩

/-- The residual of the first interval of a compact path, after removing the first
interval's own affine terminal displacement. -/
def compactBridgeLeftBlock (s t : ℝ≥0) (p : Path (s + t)) : Path s :=
  ⟨fun u => p (timeLeft s t u) -
    ((u.val : ℝ) / (s : ℝ)) * p (timeLeft s t (lastTime s)), by
      have h : Continuous (timeLeft s t) := continuous_subtype_val.subtype_mk _
      have hReal : Continuous (fun u : Iic s => (u.val : ℝ)) :=
        NNReal.continuous_coe.comp continuous_subtype_val
      exact (p.continuous.comp h).sub ((hReal.div_const _).mul continuous_const)⟩

/-- The residual of the second interval after subtracting the observed seam and its own
affine terminal displacement. -/
def compactBridgeRightBlock (s t : ℝ≥0) (p : Path (s + t)) : Path t :=
  ⟨fun u => p (timeRight s t u) - p (timeLeft s t (lastTime s)) -
    ((u.val : ℝ) / (t : ℝ)) * (p (lastTime (s + t)) - p (timeLeft s t (lastTime s))), by
      have h : Continuous (timeRight s t) :=
        (continuous_const.add continuous_subtype_val).subtype_mk _
      have hReal : Continuous (fun u : Iic t => (u.val : ℝ)) :=
        NNReal.continuous_coe.comp continuous_subtype_val
      exact ((p.continuous.comp h).sub continuous_const).sub
        ((hReal.div_const _).mul continuous_const)⟩

/-- Global endpoint detrending leaves the first original block's centered data unchanged. -/
theorem compactBridgeLeftBlock_wienerCompactBridge (s t : ℝ≥0) (hs : 0 < s)
    (w : WienerPath) :
    compactBridgeLeftBlock s t (wienerCompactBridge (s + t) w) = wienerCompactBridge s w := by
  ext u
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsum : ((s : ℝ) + t) ≠ 0 := (add_pos_of_pos_of_nonneg (by exact_mod_cast hs) t.2).ne'
  simp only [compactBridgeLeftBlock, wienerCompactBridge, timeLeft, lastTime,
    ContinuousMap.coe_mk, NNReal.coe_add]
  field_simp [hs', hsum]
  ring

/-- Global endpoint detrending leaves the second original block's centered data unchanged. -/
theorem compactBridgeRightBlock_wienerCompactBridge (s t : ℝ≥0) (ht : 0 < t)
    (w : WienerPath) :
    compactBridgeRightBlock s t (wienerCompactBridge (s + t) w) =
      wienerCompactBridge t (wienerFuture s w) := by
  ext u
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsum : ((s : ℝ) + t) ≠ 0 := (add_pos_of_nonneg_of_pos s.2 (by exact_mod_cast ht)).ne'
  simp only [compactBridgeRightBlock, wienerCompactBridge, wienerFuture, timeLeft, timeRight,
    lastTime, ContinuousMap.coe_mk, NNReal.coe_add]
  field_simp [ht', hsum]
  ring

/-- Read the physical seam height and the two independently centered path blocks. -/
def compactBridgeTwoBlockReadout (s t : ℝ≥0) (p : Path (s + t)) : ℝ × Path s × Path t :=
  (p (timeLeft s t (lastTime s)), compactBridgeLeftBlock s t p, compactBridgeRightBlock s t p)

theorem measurable_compactBridgeTwoBlockReadout (s t : ℝ≥0) :
    Measurable (compactBridgeTwoBlockReadout s t) := by
  let : CompactSpace (Iic s) := compactTime s
  let : CompactSpace (Iic t) := compactTime t
  refine (ContinuousMap.measurable_eval _).prodMk
    ((ContinuousMap.measurable_iff_eval.mpr fun u => ?_).prodMk
      (ContinuousMap.measurable_iff_eval.mpr fun u => ?_))
  · exact (ContinuousMap.measurable_eval (timeLeft s t u)).sub
      (measurable_const.mul (ContinuousMap.measurable_eval _))
  · exact ((ContinuousMap.measurable_eval (timeRight s t u)).sub
      (ContinuousMap.measurable_eval _)).sub (measurable_const.mul
        ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)))

private theorem map_separate_product_coordinates {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν]
    (ξ : Measure γ) [IsFiniteMeasure ξ] (ρ : Measure δ) [IsFiniteMeasure ρ] :
    ((μ.prod ν).prod (ξ.prod ρ)).map
        (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), p.1.2, p.2.2)) =
      (μ.prod ξ).prod (ν.prod ρ) := by
  have h : Measurable (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), p.1.2, p.2.2)) := by
    fun_prop
  apply Measure.ext_prod
  intro A B hA hB
  let μA := ((μ.prod ν).prod (ξ.prod ρ)).restrict {p | (p.1.1, p.2.1) ∈ A}
  let f (p : (α × β) × (γ × δ)) : β × δ := (p.1.2, p.2.2)
  have hf : Measurable f := h.snd
  have hRead : ∀ B : Set (β × δ), MeasurableSet B →
      (((μ.prod ν).prod (ξ.prod ρ)).map
        (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), p.1.2, p.2.2))) (A ×ˢ B) =
        (μA.map f) B := by
    intro B hB
    rw [Measure.map_apply h (hA.prod hB), Measure.map_apply hf hB,
      Measure.restrict_apply (hf hB)]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_inter_iff, mem_ofPred_eq, f]
    exact and_comm
  rw [hRead B hB, Measure.prod_prod]
  suffices hμA : μA.map f = (μ.prod ξ) A • (ν.prod ρ) by
    rw [hμA, Measure.smul_apply]
    rfl
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply hf (hU.prod hV), Measure.restrict_apply (hf (hU.prod hV)),
    Measure.smul_apply, Measure.prod_prod]
  have hSwap : Measurable (fun p : (α × β) × (γ × δ) => (p.1.1, p.2.1)) := h.fst
  let C : Set ((α × β) × (γ × δ)) := f ⁻¹' (U ×ˢ V)
  let μC := ((μ.prod ν).prod (ξ.prod ρ)).restrict C
  have hμC : μC.map (fun p => (p.1.1, p.2.1)) = (ν U * ρ V) • (μ.prod ξ) := by
    apply Measure.ext_prod
    intro I J hI hJ
    rw [Measure.map_apply hSwap (hI.prod hJ),
      Measure.restrict_apply (hSwap (hI.prod hJ)), Measure.smul_apply, Measure.prod_prod]
    rw [show ((fun p : (α × β) × (γ × δ) => (p.1.1, p.2.1)) ⁻¹' (I ×ˢ J)) ∩ C =
        (I ×ˢ U) ×ˢ (J ×ˢ V) by
      ext p
      simp only [C, f, mem_inter_iff, mem_preimage, mem_prod]
      tauto]
    simp only [Measure.prod_prod, smul_eq_mul]
    ac_rfl
  have hApply := congrArg (fun η : Measure (α × γ) => η A) hμC
  rw [Measure.map_apply hSwap hA] at hApply
  dsimp only [μC] at hApply
  rw [Measure.restrict_apply (hSwap hA), Measure.smul_apply] at hApply
  change ((μ.prod ν).prod (ξ.prod ρ)) (C ∩ _) = _
  rw [inter_comm C]
  exact hApply.trans (by simp only [smul_eq_mul, mul_comm])

private def centeredTwoBlockSeam (s t : ℝ≥0) (p : ℝ × ℝ) : ℝ :=
  ((t : ℝ) / (s + t)) * p.1 + (-((s : ℝ) / (s + t))) * p.2

private theorem centeredTwoBlockSeam_law (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    ((gaussianReal 0 s).prod (gaussianReal 0 t)).map (centeredTwoBlockSeam s t) =
      gaussianReal 0 (s * t / (s + t)) := by
  let a := (t : ℝ) / (s + t)
  let b := -((s : ℝ) / (s + t))
  have hA : Measurable (a * ·) := measurable_const.mul measurable_id
  have hB : Measurable (b * ·) := measurable_const.mul measurable_id
  have hAdd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  rw [show centeredTwoBlockSeam s t =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (a * ·) (b * ·) by rfl,
    ← Measure.map_map hAdd (hA.prodMap hB), ← Measure.map_prod_map _ _ hA hB,
    gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  change (gaussianReal (a * 0) _ ∗ gaussianReal (b * 0) _) = _
  rw [gaussianReal_conv_gaussianReal, mul_zero, mul_zero, zero_add]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div]
  have hsum : (s : ℝ) + t ≠ 0 := (add_pos (by exact_mod_cast hs) (by exact_mod_cast ht)).ne'
  dsimp [a, b]
  field_simp
  ring

/-- The genuine compact scalar bridge seam has the original Gaussian variance. Conditional
on this seam the two compact residuals are independent original scalar bridges. -/
theorem original_compactBridge_twoBlock_law (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    (W.map (wienerCompactBridge (s + t))).map (compactBridgeTwoBlockReadout s t) =
      (gaussianReal 0 (s * t / (s + t))).prod
        ((W.map (wienerCompactBridge s)).prod (W.map (wienerCompactBridge t))) := by
  let arrange (p : (ℝ × Path s) × (ℝ × Path t)) : (ℝ × ℝ) × Path s × Path t :=
    ((p.1.1, p.2.1), p.1.2, p.2.2)
  let seam : (ℝ × ℝ) × Path s × Path t → ℝ × Path s × Path t :=
    Prod.map (centeredTwoBlockSeam s t) id
  have hArrange : Measurable arrange := by unfold arrange; fun_prop
  have hSeamCoordinate : Measurable (centeredTwoBlockSeam s t) := by
    unfold centeredTwoBlockSeam
    fun_prop
  have hSeam : Measurable seam := hSeamCoordinate.prodMap measurable_id
  have hInput : Measurable (twoBlockWienerBridgeReadout s t) :=
    ((ContinuousMap.measurable_eval _).prodMk (measurable_wienerCompactBridge s)).prodMk
      (((ContinuousMap.measurable_eval _).prodMk (measurable_wienerCompactBridge t)).comp
        (measurable_wienerFuture s))
  have hRead : compactBridgeTwoBlockReadout s t ∘ wienerCompactBridge (s + t) =
      seam ∘ arrange ∘ twoBlockWienerBridgeReadout s t := by
    funext w
    apply Prod.ext
    · change wienerCompactBridge (s + t) w (timeLeft s t (lastTime s)) =
        centeredTwoBlockSeam s t (w s, (wienerFuture s w) t)
      have hsum : (s : ℝ) + t ≠ 0 := (add_pos (by exact_mod_cast hs) (by exact_mod_cast ht)).ne'
      simp only [wienerCompactBridge, wienerFuture, timeLeft, lastTime, centeredTwoBlockSeam,
        ContinuousMap.coe_mk, NNReal.coe_add]
      field_simp
      ring
    · exact Prod.ext (compactBridgeLeftBlock_wienerCompactBridge s t hs w)
        (compactBridgeRightBlock_wienerCompactBridge s t ht w)
  rw [Measure.map_map (measurable_compactBridgeTwoBlockReadout s t)
    (measurable_wienerCompactBridge (s + t)), hRead,
    ← Measure.map_map hSeam (hArrange.comp hInput), ← Measure.map_map hArrange hInput,
    original_wiener_twoBlock_terminal_bridge_law s t hs ht]
  unfold arrange
  rw [map_separate_product_coordinates]
  unfold seam
  rw [← Measure.map_prod_map _ _ hSeamCoordinate measurable_id, centeredTwoBlockSeam_law s t hs ht,
    Measure.map_id]

end WP.Probability.Wiener
