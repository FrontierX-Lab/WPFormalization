import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourTwoAnchor

/-! An interior observation after crossing the original contour seam
uses two consecutive cyclic changes of the same radial two-anchor law. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- The same one-time lifetime readout law holds after the rotated
original contour has crossed its seam. -/
theorem normalizedExcursionRadialBridgeLaw_recode_eval_of_one_lt_add (r v : I)
    (hr : (r : ℝ) < 1) (hv : (v : ℝ) < 1) (hSum : 1 < (r : ℝ) + v) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (fun e => recodeUnitContourLifetime r e v) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map (fun e => e (v : ℝ)) := by
  let s := ((r : ℝ) + v - 1).toNNReal
  let t := (1 - (v : ℝ)).toNNReal
  let u := (1 - (r : ℝ)).toNNReal
  have hsR : (s : ℝ) = (r : ℝ) + v - 1 :=
    Real.coe_toNNReal _ (sub_nonneg.mpr hSum.le)
  have htR : (t : ℝ) = 1 - (v : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hv.le)
  have huR : (u : ℝ) = 1 - (r : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hr.le)
  have hs : 0 < s := Real.toNNReal_pos.mpr (sub_pos.mpr hSum)
  have ht : 0 < t := Real.toNNReal_pos.mpr (sub_pos.mpr hv)
  have hu : 0 < u := Real.toNNReal_pos.mpr (sub_pos.mpr hr)
  have hTotal : s + t + u = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_add, hsR, htR, huR]
    push_cast
    ring
  have hCycle : t + u + s = 1 := (show t + u + s = s + t + u by ac_rfl).trans hTotal
  have hLaw := normalizedExcursionRadialBridgeLaw_twoAnchor_rotate_law s t u hs ht hu hTotal
  have hLaw' := normalizedExcursionRadialBridgeLaw_twoAnchor_rotate_law t u s ht hu hs hCycle
  let ζ := normalizedExcursionRadialBridgeLaw.toMeasure
  let R := rotateContourTwoAnchors
  let A := readNormalizedContourTwoAnchors s t
  let B := readNormalizedContourTwoAnchors t u
  let C := readNormalizedContourTwoAnchors u s
  have hA : Measurable A := measurable_readNormalizedContourTwoAnchors s t
  have hB : Measurable B := measurable_readNormalizedContourTwoAnchors t u
  have hC : Measurable C := measurable_readNormalizedContourTwoAnchors u s
  have hR : Measurable R := measurePreserving_rotateContourTwoAnchors.measurable
  have hTwice : ζ.map (R ∘ (R ∘ A)) = ζ.map C := by
    rw [← Measure.map_map hR (hR.comp hA), hLaw, Measure.map_map hR hB]
    exact hLaw'
  let f (p : ℝ × (ℝ × ℝ)) := p.2.1
  have hf : Measurable f := measurable_snd.fst
  have hAnchor := congrArg (Measure.map f) hTwice
  rw [Measure.map_map hf (hR.comp (hR.comp hA)), Measure.map_map hf hC] at hAnchor
  have hRight : f ∘ C = fun e => e (v : ℝ) := by
    funext e
    change e (↑(u + s) : ℝ) = e (v : ℝ)
    rw [NNReal.coe_add, huR, hsR]
    congr 1
    ring
  change ζ.map (fun e => recodeUnitContourLifetime r e v) = _
  rw [← hRight, ← hAnchor]
  apply Measure.map_congr
  filter_upwards [ae_endpoints_normalizedExcursionRadialBridgeLaw,
    ae_holder_normalizedExcursionRadialBridgeLaw] with e he hNon
  have he' : e ∈ rootedUnitContourLifetimes := ⟨he.1, he.2, hNon.1⟩
  rw [recodeUnitContourLifetime_apply_mem r v e he']
  change rotatedUnitContourLabels r (intervalLabelCost e r) v = f (R (R (A e)))
  rw [rotatedUnitContourLabels_apply, ite_eq_right hSum.not_ge]
  change intervalLabelCost e r ((r : ℝ) + v - 1) =
    e (s : ℝ) + e (↑(s + t) : ℝ) - 2 * finiteLifetimeCovariance e (s : ℝ) (↑(s + t) : ℝ)
  have hST : (↑(s + t) : ℝ) = (r : ℝ) := by
    rw [NNReal.coe_add, hsR, htR]
    ring
  rw [hST, hsR]
  change e r + e ((r : ℝ) + v - 1) -
    2 * finiteLifetimeCovariance e r ((r : ℝ) + v - 1) = _
  rw [add_comm (e r) (e ((r : ℝ) + v - 1))]
  unfold finiteLifetimeCovariance
  rw [uIcc_comm (r : ℝ) ((r : ℝ) + v - 1)]

end WP.V5.Brownian.MeasuredReroot
