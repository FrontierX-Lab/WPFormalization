import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourGridLaw

/-! Finite cyclic rerooting on prescribed anchors of the original
normalized continuous radial lifetime. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

private theorem rerootedNormalizedContourGridTimes_castSucc (n : ℕ) (b : Fin (n + 2) → I)
    (hb : Monotone b) (i : Fin (n + 1)) :
    (rerootedNormalizedContourGridTimes n b hb i.castSucc : ℝ) = (b i.succ : ℝ) - b 0 := by
  rw [rerootedNormalizedContourGridTimes, Fin.snoc_castSucc]
  rfl

private theorem rerootedNormalizedContourGridTimes_last (n : ℕ) (b : Fin (n + 2) → I)
    (hb : Monotone b) :
    (rerootedNormalizedContourGridTimes n b hb (Fin.last (n + 1)) : ℝ) = 1 - (b 0 : ℝ) := by
  rw [rerootedNormalizedContourGridTimes, Fin.snoc_last]
  rfl

/-- Cyclic joint distribution on a prescribed strictly ordered grid of
the original normalized Brownian contour. -/
theorem normalizedExcursionRadialBridgeLaw_finiteGrid_rotate_law (n : ℕ)
    (b : Fin (n + 2) → I) (hb : StrictMono b) (hFirst : 0 < (b 0 : ℝ))
    (hLast : (b (Fin.last (n + 1)) : ℝ) < 1) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (rotateContourGridAnchors n ∘ readNormalizedContourGrid n b) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map
        (readNormalizedContourGrid n (rerootedNormalizedContourGridTimes n b hb.monotone)) := by
  let a := (b 0 : ℝ).toNNReal
  let Δ (i : Fin (n + 1)) := ((b i.succ : ℝ) - b i.castSucc).toNNReal
  let u := (1 - (b (Fin.last (n + 1)) : ℝ)).toNNReal
  let c := rerootedNormalizedContourGridTimes n b hb.monotone
  let D := rotateContourGridDurations n Δ u
  let B (i : Fin (n + 2)) := (b i : ℝ).toNNReal
  let C (i : Fin (n + 2)) := (c i : ℝ).toNNReal
  have hA : 0 < a := Real.toNNReal_pos.mpr hFirst
  have hDiff (i : Fin (n + 1)) : 0 < (b i.succ : ℝ) - b i.castSucc :=
    sub_pos.mpr (hb Fin.castSucc_lt_succ)
  have hΔ (i : Fin (n + 1)) : 0 < Δ i := Real.toNNReal_pos.mpr (hDiff i)
  have hU : 0 < u := Real.toNNReal_pos.mpr (sub_pos.mpr hLast)
  have hBc (i : Fin (n + 2)) : (B i : ℝ) = b i := Real.coe_toNNReal _ (b i).property.1
  have hCc (i : Fin (n + 2)) : (C i : ℝ) = c i := Real.coe_toNNReal _ (c i).property.1
  have hΔc (i : Fin (n + 1)) : (Δ i : ℝ) = (b i.succ : ℝ) - b i.castSucc :=
    Real.coe_toNNReal _ (hDiff i).le
  have hUc : (u : ℝ) = 1 - (b (Fin.last (n + 1)) : ℝ) :=
    Real.coe_toNNReal _ (sub_pos.mpr hLast).le
  have hTimes : radialGridAnchorTime a (n + 1) Δ = B := by
    refine radialGridAnchorTime_congr a (n + 1) Δ B rfl fun i => ?_
    apply NNReal.eq
    rw [NNReal.coe_add, hBc, hBc, hΔc]
    ring
  have hEnd : radialGridEnd a (n + 1) Δ + u = 1 := by
    have h := congrFun hTimes (Fin.last (n + 1))
    rw [radialGridAnchorTime_last] at h
    apply NNReal.eq
    rw [h, NNReal.coe_add, hBc, hUc]
    push_cast
    ring
  have hShift (i : Fin (n + 1)) : (C i.castSucc : ℝ) = (b i.succ : ℝ) - b 0 := by
    rw [hCc]
    exact rerootedNormalizedContourGridTimes_castSucc n b hb.monotone i
  have hClose : (C (Fin.last (n + 1)) : ℝ) = 1 - (b 0 : ℝ) := by
    rw [hCc]
    exact rerootedNormalizedContourGridTimes_last n b hb.monotone
  have hRotated : radialGridAnchorTime (Δ 0) (n + 1) D = C := by
    apply radialGridAnchorTime_congr
    · apply NNReal.eq
      rw [← Fin.castSucc_zero, hShift, hΔc, Fin.castSucc_zero]
    · intro i
      apply NNReal.eq
      rw [NNReal.coe_add]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.succ_last, D, rotateContourGridDurations, Fin.snoc_last]
        rw [hClose, hShift, hUc, Fin.succ_last]
        ring
      · have hCast : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        rw [hCast, hShift, hShift]
        simp only [D, rotateContourGridDurations, Fin.snoc_castSucc]
        rw [hΔc, hCast]
        ring
  have hEndRotated : radialGridEnd (Δ 0) (n + 1) D + a = 1 :=
    (radialGridEnd_add_rotate n a Δ u).trans hEnd
  have hB := normalizedExcursionRadialBridgeLaw_finiteGrid_law n a Δ u hEnd b
    (fun i => by rw [hTimes, hBc])
  have hC := normalizedExcursionRadialBridgeLaw_finiteGrid_law n (Δ 0) D a hEndRotated c
    (fun i => by rw [hRotated, hCc])
  have hR := (measurePreserving_rotateContourGridAnchors n).measurable
  rw [← Measure.map_map hR (measurable_readNormalizedContourGrid n b),
    ← hB, Measure.map_map hR (measurable_readPinnedRadialGrid a (n + 1) Δ u),
    original_pinnedRadial_finiteGrid_rotate_law n a hA Δ hΔ u hU, hC]

/-- Directly reading the rerooted original normalized lifetime at the
cyclically shifted anchors gives its original joint grid distribution. -/
theorem normalizedExcursionRadialBridgeLaw_recode_finiteGrid_law (n : ℕ)
    (b : Fin (n + 2) → I) (hb : StrictMono b) (hFirst : 0 < (b 0 : ℝ))
    (hLast : (b (Fin.last (n + 1)) : ℝ) < 1) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (readNormalizedContourGrid n (rerootedNormalizedContourGridTimes n b hb.monotone) ∘
          recodeUnitContourLifetime (b 0)) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map
        (readNormalizedContourGrid n (rerootedNormalizedContourGridTimes n b hb.monotone)) := by
  rw [← normalizedExcursionRadialBridgeLaw_finiteGrid_rotate_law n b hb hFirst hLast]
  apply Measure.map_congr
  filter_upwards [ae_endpoints_normalizedExcursionRadialBridgeLaw,
    ae_holder_normalizedExcursionRadialBridgeLaw] with e he hNon
  exact readNormalizedContourGrid_recode n b hb.monotone e ⟨he.1, he.2, hNon.1⟩

end WP.V5.Brownian.MeasuredReroot
