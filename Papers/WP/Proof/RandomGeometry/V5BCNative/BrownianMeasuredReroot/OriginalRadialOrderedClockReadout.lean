import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalOrderedClockPhysicalAnchors
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourGridLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformRadialGridLaw

/-! The physical radial grid observations are the actual heights and gap minima of a
single original normalized excursion at the true ordered clock. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- The interior anchor times in the native pinned radial grid coincide with the original
ordered sample times. -/
theorem radialGridAnchorTime_originalClockNNGrid (n : ℕ) {T : ℝ} (hT : 0 < T)
    {v : Fin (n + 1) → ℝ} (hv : v ∈ originalOrderedClockTimes T (n + 1)) :
    let W := originalClockNNGrid (n + 1) T v
    let Δ : Fin n → ℝ≥0 := fun i => W i.castSucc.succ
    radialGridAnchorTime (W 0) n Δ = fun i => (v i).toNNReal := by
  intro W Δ
  refine radialGridAnchorTime_congr _ n Δ _ ?_ (fun i => ?_)
  · rfl
  · apply NNReal.eq
    have hW := originalClockGaps_pos (n + 1) hT hv i.castSucc.succ
    change ((v i.succ).toNNReal : ℝ) =
      (((v i.castSucc).toNNReal + (originalClockGaps (n + 1) T v i.castSucc.succ).toNNReal) :
        ℝ≥0)
    rw [NNReal.coe_add, Real.coe_toNNReal _ (hv.1 i.succ).1.le,
      Real.coe_toNNReal _ (hv.1 i.castSucc).1.le, Real.coe_toNNReal _ hW.le,
      originalClockGaps_eq_succ_sub]
    have hFirst : i.castSucc.succ.succ = i.succ.castSucc.succ := rfl
    have hSecond : i.castSucc.succ.castSucc = i.castSucc.castSucc.succ := rfl
    rw [hFirst, hSecond]
    simp only [originalClockFullAnchors, Fin.cons_succ, Fin.snoc_castSucc]
    ring

/-- A direct readout of the original continuous radial path at the actual physical samples. -/
def readOriginalRadialOrderedClock (n : ℕ) (v : Fin (n + 1) → ℝ) (e : C(ℝ, ℝ)) :
    RadialGridData n :=
  (e (v 0), (fun i => e (v i.succ)),
    fun i => finiteLifetimeCovariance e (v i.castSucc) (v i.succ))

theorem measurable_readOriginalRadialOrderedClock (n : ℕ) (v : Fin (n + 1) → ℝ) :
    Measurable (readOriginalRadialOrderedClock n v) := by
  refine (ContinuousMap.measurable_eval _).prodMk
    ((measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval _).prodMk
      (measurable_pi_iff.mpr fun i => ?_))
  exact (continuous_finiteLifetimeCovariance.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))).measurable

private theorem originalScaledRadialLaw_one :
    (scaledExcursionRadialBridgeLaw 1).toMeasure =
      normalizedExcursionRadialBridgeLaw.toMeasure := by
  have hId : scaledRadialLifetime 1 = id := by
    funext e
    ext x
    change (1 : ℝ) ^ 2 * e (x / (1 : ℝ) ^ 4) = e x
    simp
  change normalizedExcursionRadialBridgeLaw.toMeasure.map (scaledRadialLifetime 1) = _
  rw [hId, Measure.map_id]

/-- The normalized pinned radial law at the actual physical grid times reads the same
observations as the original continuous radial lifetime on those exact sample times. -/
theorem originalPinnedRadialGrid_eq_readOriginalOrderedClock (n : ℕ)
    (v : Fin (n + 1) → ℝ) (hv : v ∈ originalOrderedClockTimes 1 (n + 1))
    (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    let W := originalClockNNGrid (n + 1) 1 v
    let a := W 0
    let Δ : Fin n → ℝ≥0 := fun i => W i.castSucc.succ
    let u := W (Fin.last (n + 1))
    (∫⁻ B, F (readPinnedRadialGrid a n Δ u B) ∂radialWienerCoordinatesLaw) =
      ∫⁻ e, F (readOriginalRadialOrderedClock n v e)
        ∂normalizedExcursionRadialBridgeLaw.toMeasure := by
  intro W a Δ u
  let s := radialGridEnd a n Δ
  have hSum : ∑ i, W i = 1 := by
    rw [← scalarGridDuration_eq_sum, scalarGridDuration_originalClockNNGrid _ zero_lt_one hv,
      Real.toNNReal_one]
  have hTotal : s + u = 1 := by
    unfold s
    rw [radialGridEnd_eq_sum, ← hSum, Fin.sum_univ_succ]
    rw [Fin.sum_univ_castSucc (fun i : Fin (n + 1) => W i.succ)]
    simp only [Fin.succ_last, a, Δ, u]
    ring
  have hTimes (i : Fin (n + 1)) : (radialGridAnchorTime a n Δ i : ℝ) = v i := by
    rw [congrFun (radialGridAnchorTime_originalClockNNGrid n zero_lt_one hv) i,
      Real.coe_toNNReal _ (hv.1 i).1.le]
  let f := readCompactRadialGrid a n Δ ∘ restrictRadialPrefix s u
  have hf : Measurable f :=
    (measurable_readCompactRadialGrid a n Δ).comp (continuous_restrictRadialPrefix s u).measurable
  have hPinned := original_pinnedRadius_scaledExcursion_law 1 (by norm_num)
  have hTime : ((1 : ℝ) ^ 4).toNNReal = s + u := by rw [hTotal]; norm_num
  change radialWienerCoordinatesLaw.map (wienerCompactPinnedRadius ((1 : ℝ) ^ 4).toNNReal) =
    (scaledExcursionRadialBridgeLaw 1).toMeasure.map
      (compactRadialLifetime ((1 : ℝ) ^ 4).toNNReal) at hPinned
  rw [hTime, originalScaledRadialLaw_one] at hPinned
  have hLaw := congrArg (Measure.map f) hPinned
  rw [Measure.map_map hf (measurable_wienerCompactPinnedRadius (s + u)),
    Measure.map_map hf (measurable_compactRadialLifetime (s + u))] at hLaw
  have hRestrict (e : C(ℝ, ℝ)) :
      restrictRadialPrefix s u (compactRadialLifetime (s + u) e) = compactRadialLifetime s e := by
    ext t
    rfl
  have hRead : f ∘ compactRadialLifetime (s + u) = readOriginalRadialOrderedClock n v := by
    funext e
    change readCompactRadialGrid a n Δ (restrictRadialPrefix s u
      (compactRadialLifetime (s + u) e)) = _
    rw [hRestrict, readCompactRadialGrid_compactRadialLifetime]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change e (a : ℝ) = e (v 0)
      rw [← hTimes 0, radialGridAnchorTime_zero]
    · funext i
      change e (radialGridAnchorTime a n Δ i.succ : ℝ) = e (v i.succ)
      rw [hTimes]
    · funext i
      change finiteLifetimeCovariance e (radialGridAnchorTime a n Δ i.castSucc : ℝ)
          (radialGridAnchorTime a n Δ i.succ : ℝ) = _
      rw [hTimes, hTimes]
      rfl
  rw [hRead] at hLaw
  change radialWienerCoordinatesLaw.map (readPinnedRadialGrid a n Δ u) = _ at hLaw
  rw [← lintegral_map hF (measurable_readPinnedRadialGrid _ _ _ _), hLaw,
    lintegral_map hF (measurable_readOriginalRadialOrderedClock _ _)]

end WP.V5.Brownian.MeasuredReroot
