import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformOrdinaryGridLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialFiniteGridReroot

/-! Observe the original pinned radial bridge at any strictly ordered physical times
and integrate its physical gap density factors over the actual time simplex. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

/-- The genuine radial entrance, all inter-anchor distances, and the terminal gap. -/
def originalRadialGridGapLengths (n : ℕ) (p : RadialGridData n) : Fin (n + 2) → ℝ :=
  Fin.cons p.1 (Fin.snoc (radialGridInteriorDistances n p) (lastRadialGridHeight n p))

private theorem measurable_radialGridHeightAt (n : ℕ) (i : Fin (n + 1)) :
    Measurable (fun p : RadialGridData n => radialGridHeights n p i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd.fst

theorem measurable_originalRadialGridGapLengths (n : ℕ) :
    Measurable (originalRadialGridGapLengths n) := by
  refine measurable_pi_iff.mpr fun i => Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · change Measurable (fun p : RadialGridData n =>
      (Fin.snoc (radialGridInteriorDistances n p) (lastRadialGridHeight n p) :
        Fin (n + 1) → ℝ) j)
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.snoc_last]
      exact measurable_lastRadialGridHeight n
    · simp only [Fin.snoc_castSucc, radialGridInteriorDistances]
      exact ((measurable_radialGridHeightAt n k.castSucc).add
        (measurable_radialGridHeightAt n k.succ)).sub
        (measurable_const.mul ((measurable_pi_apply k).comp measurable_snd.snd))

private theorem lastRadialGridHeight_original_height (n : ℕ) (p : RadialGridData n) :
    lastRadialGridHeight n p = radialGridHeights n p (Fin.last n) := by
  cases n with
  | zero => rfl
  | succ n => rw [← Fin.succ_last, radialGridHeights, Fin.cons_succ, lastRadialGridHeight]

/-- The sum of all physical gap distances in the actual radial grid. -/
theorem sum_originalRadialGridGapLengths (n : ℕ) (p : RadialGridData n) :
    ∑ i, originalRadialGridGapLengths n p i = radialClosedGridGapSum n p := by
  rw [Fin.sum_univ_succ]
  change p.1 + (∑ i, (Fin.snoc (radialGridInteriorDistances n p) (lastRadialGridHeight n p) :
    Fin (n + 1) → ℝ) i) = _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, radialGridInteriorDistances, radialClosedGridGapSum,
    lastRadialGridHeight_original_height]
  ring

/-- With independent uniform physical times conditioned into strict order, the exact
original pinned radial grid density is the original time convolution, before the
normalizing factorial for the order statistic is applied. -/
theorem original_uniformRadialGrid_lintegral (n : ℕ)
    (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ v in originalOrderedClockTimes 1 (n + 1),
      let W := originalClockNNGrid (n + 1) 1 v
      let a := W 0
      let Δ : Fin n → ℝ≥0 := fun i => W i.castSucc.succ
      let u := W (Fin.last (n + 1))
      ∫⁻ B, F (readCompactRadialGrid a n Δ
        (restrictRadialPrefix (radialGridEnd a n Δ) u
          (wienerCompactPinnedRadius (radialGridEnd a n Δ + u) B))) ∂radialWienerCoordinatesLaw) =
      ∫⁻ p in radialGridDensitySupport n, contourGapTimeSimplex 1
        (List.ofFn (originalRadialGridGapLengths n p)) * ((radialPinningHeat 1 0)⁻¹ * F p) := by
  let E := radialGridDensitySupport n
  let d := originalRadialGridGapLengths n
  let c := (radialPinningHeat 1 0)⁻¹
  have hE : MeasurableSet E := measurableSet_radialGridDensitySupport n
  have hd : Measurable d := measurable_originalRadialGridGapLengths n
  refine Eq.trans ?_ (original_orderedClockGapProduct_lintegral_swap E hE (n + 1) 1 d hd
    (fun p => c * F p) (measurable_const.mul hF))
  refine setLIntegral_congr_fun (measurableSet_originalOrderedClockTimes 1 (n + 1)) fun v hv => ?_
  let W := originalClockNNGrid (n + 1) 1 v
  let a := W 0
  let Δ : Fin n → ℝ≥0 := fun i => W i.castSucc.succ
  let u := W (Fin.last (n + 1))
  have hW : ∀ i, 0 < W i := originalClockNNGrid_pos (n + 1) zero_lt_one hv
  have hSum : ∑ i, W i = 1 := by
    rw [← scalarGridDuration_eq_sum, scalarGridDuration_originalClockNNGrid _ zero_lt_one hv,
      Real.toNNReal_one]
  have hTotal : radialGridEnd a n Δ + u = 1 := by
    rw [radialGridEnd_eq_sum, ← hSum, Fin.sum_univ_succ]
    rw [Fin.sum_univ_castSucc (fun i : Fin (n + 1) => W i.succ)]
    simp only [Fin.succ_last, a, Δ, u]
    ring
  change (∫⁻ B, F (readCompactRadialGrid a n Δ
    (restrictRadialPrefix (radialGridEnd a n Δ) u
      (wienerCompactPinnedRadius (radialGridEnd a n Δ + u) B))) ∂radialWienerCoordinatesLaw) = _
  rw [original_pinnedRadial_finiteGrid_density a (hW 0) n Δ (fun i => hW i.castSucc.succ)
    u (hW (Fin.last (n + 1))) F hF]
  refine setLIntegral_congr_fun hE fun p _ => ?_
  unfold radialPinnedGridWeight
  rw [hTotal]
  have hProduct : originalClockGapProduct (n + 1) 1 (d p) v =
      (ENNReal.ofReal (contourGapDensity a p.1) *
        ∏ i : Fin n, ENNReal.ofReal (contourGapDensity (Δ i)
          (radialGridInteriorDistances n p i))) *
        ENNReal.ofReal (contourGapDensity u (lastRadialGridHeight n p)) := by
    change (∏ i : Fin (n + 2), ENNReal.ofReal (contourGapDensity (W i) (d p i))) = _
    rw [Fin.prod_univ_succ]
    rw [Fin.prod_univ_castSucc (fun i : Fin (n + 1) =>
      ENNReal.ofReal (contourGapDensity (W i.succ) (d p i.succ)))]
    have hLast : d p (Fin.last n).succ = lastRadialGridHeight n p := by
      unfold d originalRadialGridGapLengths
      rw [Fin.cons_succ, Fin.snoc_last]
    rw [hLast, Fin.succ_last]
    simp only [d, originalRadialGridGapLengths, Fin.cons_zero, Fin.cons_succ,
      Fin.snoc_castSucc, ← mul_assoc, a, Δ, u]
  rw [hProduct]
  unfold c
  ac_rfl

end WP.V5.Brownian.MeasuredReroot
