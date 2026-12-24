import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialFiniteGridDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourGridAnchorSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourGridGapWeights

/-! The exact cyclic transport on every ordered finite grid of the original
pinned radial Wiener law. -/

noncomputable section
set_option autoImplicit false

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

theorem radialGridEnd_eq_sum (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) :
    radialGridEnd a n Δ = a + ∑ i, Δ i := by
  induction n with
  | zero => simp [radialGridEnd]
  | succ n ih => rw [radialGridEnd, ih, Fin.sum_univ_castSucc Δ, add_assoc]

theorem radialGridEnd_add_rotate (n : ℕ) (a : ℝ≥0) (Δ : Fin (n + 1) → ℝ≥0) (u : ℝ≥0) :
    radialGridEnd (Δ 0) (n + 1) (rotateContourGridDurations n Δ u) + a =
      radialGridEnd a (n + 1) Δ + u := by
  rw [radialGridEnd_eq_sum, radialGridEnd_eq_sum,
    Fin.sum_univ_castSucc (rotateContourGridDurations n Δ u), Fin.sum_univ_succ Δ]
  simp only [rotateContourGridDurations, Fin.snoc_castSucc, Fin.snoc_last]
  ac_rfl

private theorem radialGridDensitySupport_eq_contourGridAnchorSupport (n : ℕ) :
    radialGridDensitySupport (n + 1) = contourGridAnchorSupport n := by
  ext p
  change (0 < p.1 ∧ ∀ i : Fin (n + 1), p.2.2 i ∈ Ioo 0
    (min (contourGridHeights n p i.castSucc) (contourGridHeights n p i.succ))) ↔ _
  constructor
  · exact fun h => h.2
  · intro h
    have hFirst := h (0 : Fin (n + 1))
    have hBound : p.2.2 0 < p.1 := hFirst.2.trans_le (min_le_left _ _)
    exact ⟨hFirst.1.trans hBound, h⟩

private theorem measurePreserving_rotateContourGridAnchors_restrict (n : ℕ) :
    MeasurePreserving (rotateContourGridAnchors n)
      (volume.restrict (radialGridDensitySupport (n + 1)))
      (volume.restrict (radialGridDensitySupport (n + 1))) := by
  rw [radialGridDensitySupport_eq_contourGridAnchorSupport]
  let S := contourGridAnchorSupport n
  have hS : MeasurableSet S := measurableSet_contourGridAnchorSupport n
  have hR : MeasurePreserving (rotateContourGridAnchors n) :=
    measurePreserving_rotateContourGridAnchors n
  have hPre : rotateContourGridAnchors n ⁻¹' S = S :=
    Set.ext (rotateContourGridAnchors_mem_support_iff n)
  have h := Measure.restrict_map (μ := volume) hR.measurable hS
  rw [hPre, hR.map_eq] at h
  exact ⟨hR.measurable, h.symm⟩

private theorem radialPinnedGridWeight_rotate (n : ℕ) (a : ℝ≥0)
    (Δ : Fin (n + 1) → ℝ≥0) (u : ℝ≥0) (p : ContourGridAnchorData n) :
    radialPinnedGridWeight (Δ 0) (n + 1) (rotateContourGridDurations n Δ u) a
        (rotateContourGridAnchors n p) =
      radialPinnedGridWeight a (n + 1) Δ u p := by
  have h (v : ℝ≥0) (D : Fin (n + 1) → ℝ≥0) (w : ℝ≥0) (q : ContourGridAnchorData n) :
      radialPinnedGridWeight v (n + 1) D w q =
        (radialPinningHeat (radialGridEnd v (n + 1) D + w) 0)⁻¹ *
          contourGridGapWeight n v D w q := rfl
  rw [h, h, radialGridEnd_add_rotate, contourGridGapWeight_rotate]

private theorem measurable_radialPinnedGridWeight (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0)
    (u : ℝ≥0) : Measurable (radialPinnedGridWeight a n Δ u) :=
  measurable_const.mul ((measurable_radialGridGapProduct a n Δ).mul
    ((measurable_contourGapWeightFactor u).comp (measurable_lastRadialGridHeight n)))

/-- Read a full physical grid on the actual same Wiener bridge at its
specified total duration. -/
def readPinnedRadialGrid (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) (u : ℝ≥0)
    (B : RadialWienerCoordinates) : RadialGridData n :=
  let s := radialGridEnd a n Δ
  readCompactRadialGrid a n Δ (restrictRadialPrefix s u (wienerCompactPinnedRadius (s + u) B))

theorem measurable_readPinnedRadialGrid (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) (u : ℝ≥0) :
    Measurable (readPinnedRadialGrid a n Δ u) :=
  (measurable_readCompactRadialGrid a n Δ).comp
    ((continuous_restrictRadialPrefix (radialGridEnd a n Δ) u).measurable.comp
      (measurable_wienerCompactPinnedRadius (radialGridEnd a n Δ + u)))

/-- Every Borel statistic of the full height/minimum grid on the actual
original pinned radial bridge satisfies the cyclic transport law. -/
theorem original_pinnedRadial_finiteGrid_rotate_law (n : ℕ) (a : ℝ≥0) (ha : 0 < a)
    (Δ : Fin (n + 1) → ℝ≥0) (hΔ : ∀ i, 0 < Δ i) (u : ℝ≥0) (hu : 0 < u) :
    radialWienerCoordinatesLaw.map
        (rotateContourGridAnchors n ∘ readPinnedRadialGrid a (n + 1) Δ u) =
      radialWienerCoordinatesLaw.map
        (readPinnedRadialGrid (Δ 0) (n + 1) (rotateContourGridDurations n Δ u) a) := by
  ext U hU
  let F : ContourGridAnchorData n → ℝ≥0∞ := U.indicator 1
  have hF : Measurable F := measurable_one.indicator hU
  let R := rotateContourGridAnchors n
  let D := rotateContourGridDurations n Δ u
  let L := readPinnedRadialGrid a (n + 1) Δ u
  let L' := readPinnedRadialGrid (Δ 0) (n + 1) D a
  let W' := radialPinnedGridWeight (Δ 0) (n + 1) D a
  have hR := measurePreserving_rotateContourGridAnchors_restrict n
  have hL := measurable_readPinnedRadialGrid a (n + 1) Δ u
  have hL' := measurable_readPinnedRadialGrid (Δ 0) (n + 1) D a
  have hD (i : Fin (n + 1)) : 0 < D i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [D, rotateContourGridDurations, Fin.snoc_last] using hu
    · simpa only [D, rotateContourGridDurations, Fin.snoc_castSucc] using hΔ j.succ
  change radialWienerCoordinatesLaw.map (R ∘ L) U = radialWienerCoordinatesLaw.map L' U
  rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU,
    lintegral_map hF (hR.measurable.comp hL), lintegral_map hF hL']
  calc
    _ = ∫⁻ p in radialGridDensitySupport (n + 1),
        radialPinnedGridWeight a (n + 1) Δ u p * F (R p) :=
      original_pinnedRadial_finiteGrid_density a ha (n + 1) Δ hΔ u hu
        (F ∘ R) (hF.comp hR.measurable)
    _ = ∫⁻ p in radialGridDensitySupport (n + 1), W' (R p) * F (R p) :=
      lintegral_congr fun p => by
        change radialPinnedGridWeight a (n + 1) Δ u p * F (R p) =
          radialPinnedGridWeight (Δ 0) (n + 1) D a (rotateContourGridAnchors n p) * F (R p)
        rw [radialPinnedGridWeight_rotate]
    _ = ∫⁻ p in radialGridDensitySupport (n + 1), W' p * F p :=
      hR.lintegral_comp ((measurable_radialPinnedGridWeight (Δ 0) (n + 1) D a).mul hF)
    _ = _ := (original_pinnedRadial_finiteGrid_density (Δ 0) (hΔ 0) (n + 1) D hD a ha F hF).symm

end WP.V5.Brownian.MeasuredReroot
