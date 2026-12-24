import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeContourMap
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialTwoAnchorRerootLaw
import Papers.WP.Proof.Probability.OriginalWienerPinnedRadialScaling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts

/-! Read the actual two anchors and the gap minimum on the original
normalized radial lifetime, with no change of path coordinates. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

/-- The actual lifetime heights and the minimum of its original
contour arc between two prescribed ordered times. -/
def readNormalizedContourTwoAnchors (s t : ℝ≥0) (e : C(ℝ, ℝ)) : ℝ × (ℝ × ℝ) :=
  (e (s : ℝ), e (↑(s + t) : ℝ), finiteLifetimeCovariance e (s : ℝ) (↑(s + t) : ℝ))

theorem measurable_readNormalizedContourTwoAnchors (s t : ℝ≥0) :
    Measurable (readNormalizedContourTwoAnchors s t) :=
  (ContinuousMap.measurable_eval (s : ℝ)).prodMk
    ((ContinuousMap.measurable_eval (↑(s + t) : ℝ)).prodMk
      ((continuous_finiteLifetimeCovariance.comp (show Continuous
          (fun e : C(ℝ, ℝ) => (e, ((s : ℝ), (↑(s + t) : ℝ)))) by fun_prop)).measurable))

private def readCompactContourTwoAnchors (s t u : ℝ≥0) (p : C(Iic (s + t + u), ℝ)) :
    ℝ × (ℝ × ℝ) :=
  let g := restrictRadialPrefix (s + t) u p
  (restrictRadialPrefix s t g ⟨s, mem_Iic.mpr le_rfl⟩,
    g ⟨s + t, mem_Iic.mpr le_rfl⟩, compactWienerMinimum t (compactRadialGap s t g))

private theorem measurable_readCompactContourTwoAnchors (s t u : ℝ≥0) :
    Measurable (readCompactContourTwoAnchors s t u) := by
  have hg := (continuous_restrictRadialPrefix (s + t) u).measurable
  exact ((ContinuousMap.measurable_eval _).comp
    ((continuous_restrictRadialPrefix s t).measurable.comp hg)).prodMk
      (((ContinuousMap.measurable_eval _).comp hg).prodMk
        ((measurable_compactWienerMinimum t).comp ((measurable_compactRadialGap s t).comp hg)))

private theorem readCompactContourTwoAnchors_eq (s t u : ℝ≥0) (e : C(ℝ, ℝ)) :
    readCompactContourTwoAnchors s t u (compactRadialLifetime (s + t + u) e) =
      readNormalizedContourTwoAnchors s t e := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  have hst : (s : ℝ) ≤ (↑(s + t) : ℝ) := by
    rw [NNReal.coe_add]
    exact le_add_of_nonneg_right t.property
  change sInf (range (fun j : Iic t => e (↑(s + j.val) : ℝ))) =
    sInf (e '' uIcc (s : ℝ) (↑(s + t) : ℝ))
  rw [uIcc_of_le hst]
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(↑(s + j.val) : ℝ), ⟨?_, ?_⟩, rfl⟩
    · rw [NNReal.coe_add]
      exact le_add_of_nonneg_right j.val.property
    · exact_mod_cast (add_le_add (show s ≤ s from le_rfl) j.property)
  · rintro ⟨v, hv, rfl⟩
    have hLow := sub_nonneg.mpr hv.1
    have hHigh : (v - (s : ℝ)).toNNReal ≤ t := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      rw [NNReal.coe_add] at hv
      linarith only [hv.2]
    refine ⟨⟨(v - (s : ℝ)).toNNReal, mem_Iic.mpr hHigh⟩, ?_⟩
    change e (↑(s + (v - (s : ℝ)).toNNReal) : ℝ) = e v
    rw [NNReal.coe_add, Real.coe_toNNReal _ hLow]
    congr 1
    ring

private theorem scaledRadialLifetime_one_map :
    (scaledExcursionRadialBridgeLaw 1).toMeasure =
      normalizedExcursionRadialBridgeLaw.toMeasure := by
  have hId : scaledRadialLifetime 1 = id := by
    funext e
    ext x
    change (1 : ℝ) ^ 2 * e (x / (1 : ℝ) ^ 4) = e x
    simp
  change normalizedExcursionRadialBridgeLaw.toMeasure.map (scaledRadialLifetime 1) = _
  rw [hId, Measure.map_id]

/-- The compact originally pinned observation and the literal normalized
radial observation have the same exact two-anchor marginal. -/
theorem normalizedExcursionRadialBridgeLaw_twoAnchor_law
    (s t u : ℝ≥0) (hDuration : s + t + u = 1) :
    radialWienerCoordinatesLaw.map (readPinnedContourTwoAnchors s t u) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map (readNormalizedContourTwoAnchors s t) := by
  have hPinned := original_pinnedRadius_scaledExcursion_law 1 (by norm_num)
  have hTime : ((1 : ℝ) ^ 4).toNNReal = s + t + u := by rw [hDuration]; norm_num
  change radialWienerCoordinatesLaw.map (wienerCompactPinnedRadius ((1 : ℝ) ^ 4).toNNReal) =
    (scaledExcursionRadialBridgeLaw 1).toMeasure.map
      (compactRadialLifetime ((1 : ℝ) ^ 4).toNNReal) at hPinned
  rw [hTime, scaledRadialLifetime_one_map] at hPinned
  let f := readCompactContourTwoAnchors s t u
  have hf : Measurable f := measurable_readCompactContourTwoAnchors s t u
  have hTransport := congrArg (Measure.map f) hPinned
  rw [Measure.map_map hf (measurable_wienerCompactPinnedRadius (s + t + u)),
    Measure.map_map hf (measurable_compactRadialLifetime (s + t + u))] at hTransport
  have hEq : f ∘ compactRadialLifetime (s + t + u) = readNormalizedContourTwoAnchors s t :=
    funext (readCompactContourTwoAnchors_eq s t u)
  rw [hEq] at hTransport
  exact hTransport

/-- Under the exact normalized radial law the original two-anchor
coordinates follow the same cyclic distribution as the pinned readout. -/
theorem normalizedExcursionRadialBridgeLaw_twoAnchor_rotate_law
    (s t u : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hDuration : s + t + u = 1) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (rotateContourTwoAnchors ∘ readNormalizedContourTwoAnchors s t) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map (readNormalizedContourTwoAnchors t u) := by
  have hCycle : t + u + s = 1 := (show t + u + s = s + t + u by ac_rfl).trans hDuration
  rw [← Measure.map_map measurePreserving_rotateContourTwoAnchors.measurable
    (measurable_readNormalizedContourTwoAnchors s t),
    ← normalizedExcursionRadialBridgeLaw_twoAnchor_law s t u hDuration,
    Measure.map_map measurePreserving_rotateContourTwoAnchors.measurable
      (measurable_readPinnedContourTwoAnchors s t u),
    original_pinnedRadial_twoAnchor_rotate_law s t u hs ht hu,
    normalizedExcursionRadialBridgeLaw_twoAnchor_law t u s hCycle]

/-- Before crossing the seam, a single observed height of the
original rerooted lifetime has the original normalized radial law at
the same elapsed time. The two-anchor theorem supplies its exact law. -/
theorem normalizedExcursionRadialBridgeLaw_recode_eval_of_add_lt_one (r v : I)
    (hr : 0 < (r : ℝ)) (hv : 0 < (v : ℝ)) (hSum : (r : ℝ) + v < 1) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (fun e => recodeUnitContourLifetime r e v) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map (fun e => e (v : ℝ)) := by
  let s := (r : ℝ).toNNReal
  let t := (v : ℝ).toNNReal
  let u := (1 - (r : ℝ) - v).toNNReal
  have hsR : (s : ℝ) = r := Real.coe_toNNReal _ hr.le
  have htR : (t : ℝ) = v := Real.coe_toNNReal _ hv.le
  have hu : 0 < 1 - (r : ℝ) - v := by linarith only [hSum]
  have hTotal : s + t + u = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_add, hsR, htR, Real.coe_toNNReal _ hu.le]
    push_cast
    ring
  have hLaw := normalizedExcursionRadialBridgeLaw_twoAnchor_rotate_law s t u
    (Real.toNNReal_pos.mpr hr) (Real.toNNReal_pos.mpr hv) (Real.toNNReal_pos.mpr hu) hTotal
  have hAnchor := congrArg (Measure.map (Prod.fst : ℝ × (ℝ × ℝ) → ℝ)) hLaw
  let f := rotateContourTwoAnchors ∘ readNormalizedContourTwoAnchors s t
  have hf : Measurable f :=
    measurePreserving_rotateContourTwoAnchors.measurable.comp
      (measurable_readNormalizedContourTwoAnchors s t)
  change (normalizedExcursionRadialBridgeLaw.toMeasure.map f).map Prod.fst =
    (normalizedExcursionRadialBridgeLaw.toMeasure.map (readNormalizedContourTwoAnchors t u)).map
      Prod.fst at hAnchor
  rw [Measure.map_map measurable_fst hf,
    Measure.map_map measurable_fst (measurable_readNormalizedContourTwoAnchors t u)] at hAnchor
  have hRight : (Prod.fst ∘ readNormalizedContourTwoAnchors t u) = fun e => e (v : ℝ) := by
    funext e
    change e (t : ℝ) = e (v : ℝ)
    rw [htR]
  rw [← hRight, ← hAnchor]
  apply Measure.map_congr
  filter_upwards [ae_endpoints_normalizedExcursionRadialBridgeLaw,
    ae_holder_normalizedExcursionRadialBridgeLaw] with e he hNon
  have he' : e ∈ rootedUnitContourLifetimes := ⟨he.1, he.2, hNon.1⟩
  rw [recodeUnitContourLifetime_apply_mem r v e he']
  change rotatedUnitContourLabels r (intervalLabelCost e r) v =
    (rotateContourTwoAnchors (readNormalizedContourTwoAnchors s t e)).1
  rw [rotatedUnitContourLabels_apply, ite_eq_left hSum.le]
  change intervalLabelCost e r ((r : ℝ) + v) =
    e (s : ℝ) + e (↑(s + t) : ℝ) - 2 * finiteLifetimeCovariance e (s : ℝ) (↑(s + t) : ℝ)
  rw [NNReal.coe_add, hsR, htR]
  rfl

end WP.V5.Brownian.MeasuredReroot
