import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialGridDensityCoordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootDriftCancel

/-! Product Lebesgue densities for every finite grid of the original radial
Wiener path and its bridge. -/

noncomputable section
set_option autoImplicit false

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

private theorem lintegral_radialGridSupport_zero (F : RadialGridData 0 → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ p in radialGridDensitySupport 0, F p) =
      ∫⁻ x in Ioi (0 : ℝ), F (firstRadialGridData x) := by
  let S := radialGridDensitySupport 0
  let z : Fin 0 → ℝ := fun _ => 0
  have hS : MeasurableSet S := measurableSet_radialGridDensitySupport 0
  have hπ : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac z := Measure.volume_pi_eq_dirac z
  have hVol : (volume : Measure (RadialGridData 0)) =
      (volume : Measure ℝ).map (firstRadialGridData) := by
    change (volume : Measure ℝ).prod ((volume : Measure (Fin 0 → ℝ)).prod volume) = _
    rw [hπ, Measure.dirac_prod_dirac, Measure.prod_dirac]
    rfl
  have hFirst : Measurable firstRadialGridData :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  change (∫⁻ p in S, F p) = _
  rw [← lintegral_indicator hS, hVol, lintegral_map (hF.indicator hS) hFirst,
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro x
  have hMem : firstRadialGridData x ∈ S ↔ x ∈ Ioi (0 : ℝ) :=
    ⟨fun h => h.1, fun h => ⟨h, isEmptyElim⟩⟩
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, indicator_of_mem (hMem.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (hMem.not.mpr hx)]

private theorem lintegral_radialGridSupport_append (n : ℕ)
    (F : RadialGridData (n + 1) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in radialGridDensitySupport (n + 1), F p) =
      ∫⁻ p in radialGridDensitySupport n, ∫⁻ y in Ioi (0 : ℝ),
        ∫⁻ m in Ioo 0 (min (lastRadialGridHeight n p) y), F (appendRadialGridGap n (p, y, m)) := by
  let S := radialGridDensitySupport (n + 1)
  let R := appendRadialGridGap n
  have hS : MeasurableSet S := measurableSet_radialGridDensitySupport (n + 1)
  have hOld : MeasurableSet (radialGridDensitySupport n) := measurableSet_radialGridDensitySupport n
  have hR : MeasurePreserving R := measurePreserving_appendRadialGridGap n
  let G := S.indicator F ∘ R
  have hG : Measurable G := (hF.indicator hS).comp hR.measurable
  change (∫⁻ p in S, F p) = _
  rw [← lintegral_indicator hS, ← hR.lintegral_comp (hF.indicator hS)]
  change (∫⁻ q, G q ∂(volume : Measure (RadialGridData n)).prod volume) = _
  rw [lintegral_prod _ hG.aemeasurable, ← lintegral_indicator hOld]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ radialGridDensitySupport n
  · rw [indicator_of_mem hp]
    have hSection : Measurable (fun w : ℝ × ℝ => G (p, w)) :=
      hG.comp measurable_prodMk_left
    change (∫⁻ w, G (p, w) ∂(volume : Measure ℝ).prod volume) = _
    rw [lintegral_prod _ hSection.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro m
      have hMem : R (p, y, m) ∈ S ↔ m ∈ Ioo 0 (min (lastRadialGridHeight n p) y) := by
        rw [appendRadialGridGap_support_iff]
        exact ⟨fun h => h.2.2, fun hm => ⟨hp, hy, hm⟩⟩
      change S.indicator F (R (p, y, m)) =
        (Ioo 0 (min (lastRadialGridHeight n p) y)).indicator
          (fun m => F (R (p, y, m))) m
      by_cases hm : m ∈ Ioo 0 (min (lastRadialGridHeight n p) y)
      · rw [indicator_of_mem hm, indicator_of_mem (hMem.mpr hm)]
      · rw [indicator_of_notMem hm, indicator_of_notMem (hMem.not.mpr hm)]
    · rw [indicator_of_notMem hy]
      have hZero : (fun m => G (p, y, m)) = 0 := by
        funext m
        exact indicator_of_notMem (fun hm : R (p, y, m) ∈ S =>
          hy ((appendRadialGridGap_support_iff n (p, y, m)).mp hm).2.1) _
      rw [hZero]
      exact lintegral_zero
  · rw [indicator_of_notMem hp]
    have hZero : (fun w => G (p, w)) = 0 := by
      funext w
      exact indicator_of_notMem (fun hw : R (p, w) ∈ S =>
        hp ((appendRadialGridGap_support_iff n (p, w)).mp hw).1) _
    rw [hZero]
    exact lintegral_zero

private theorem radialUnpinnedGridWeight_ne_top (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0)
    (p : RadialGridData n) : radialUnpinnedGridWeight a n Δ p ≠ ∞ := by
  unfold radialUnpinnedGridWeight
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top

/-- The whole physical finite grid has a single product Lebesgue density
on its strict height/minimum support. -/
theorem radialGridExpectation_eq_lintegral_density (a : ℝ≥0) (n : ℕ)
    (Δ : Fin n → ℝ≥0) (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    radialGridExpectation a n Δ F =
      ∫⁻ p in radialGridDensitySupport n, radialUnpinnedGridWeight a n Δ p * F p := by
  induction n with
  | zero =>
    rw [radialGridExpectation,
      lintegral_radialGridSupport_zero (fun p => radialUnpinnedGridWeight a 0 Δ p * F p)
        ((measurable_radialUnpinnedGridWeight a 0 Δ).mul hF)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [radialEntranceDensity_eq_contourGapDensity a x hx]
    simp only [radialUnpinnedGridWeight, firstRadialGridData, lastRadialGridHeight,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [mul_comm (ENNReal.ofReal x)]
  | succ n ih =>
    let Δ₀ : Fin n → ℝ≥0 := fun i => Δ i.castSucc
    let t := Δ (Fin.last n)
    let x := lastRadialGridHeight n
    let G := F ∘ appendRadialGridGap n
    let W := radialUnpinnedGridWeight a n Δ₀
    have hG : Measurable G := hF.comp (measurePreserving_appendRadialGridGap n).measurable
    have hg := measurable_radialGapIntegral t x (measurable_lastRadialGridHeight n) G hG
    change radialGridExpectation a n Δ₀ (radialGapIntegral t x G) = _
    rw [ih Δ₀ _ hg, lintegral_radialGridSupport_append n
      (fun p => radialUnpinnedGridWeight a (n + 1) Δ p * F p)
      ((measurable_radialUnpinnedGridWeight a (n + 1) Δ).mul hF)]
    apply setLIntegral_congr_fun (measurableSet_radialGridDensitySupport n)
    intro p hp
    change W p * radialGapIntegral t x G p = _
    unfold radialGapIntegral
    rw [← lintegral_const_mul' _ _ (radialUnpinnedGridWeight_ne_top a n Δ₀ p)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp only
    rw [← mul_assoc, ← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top (radialUnpinnedGridWeight_ne_top a n Δ₀ p) ENNReal.ofReal_ne_top)]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro m _
    dsimp only
    rw [radialUnpinnedGridWeight_append a n Δ (p, y, m)
      (lastRadialGridHeight_pos_of_mem_support n p hp)]
    change _ = W p * ENNReal.ofReal (y / x p) *
      ENNReal.ofReal (contourGapDensity t (x p + y - 2 * m)) * G (p, y, m)
    dsimp only [W]
    ac_rfl

/-- The terminal pinning cancels the surviving height factor and contributes
the density of the last physical gap to height zero. -/
def radialPinnedGridWeight (a : ℝ≥0) (n : ℕ) (Δ : Fin n → ℝ≥0) (u : ℝ≥0)
    (p : RadialGridData n) : ℝ≥0∞ :=
  (radialPinningHeat (radialGridEnd a n Δ + u) 0)⁻¹ *
    (ENNReal.ofReal (contourGapDensity a p.1) *
      (∏ i : Fin n, ENNReal.ofReal (contourGapDensity (Δ i) (radialGridInteriorDistances n p i))) *
      ENNReal.ofReal (contourGapDensity u (lastRadialGridHeight n p)))

/-- Product density of the actual jointly observed pinned radial grid. -/
theorem original_pinnedRadial_finiteGrid_density (a : ℝ≥0) (ha : 0 < a)
    (n : ℕ) (Δ : Fin n → ℝ≥0) (hΔ : ∀ i, 0 < Δ i) (u : ℝ≥0) (hu : 0 < u)
    (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ B, F (readCompactRadialGrid a n Δ
        (restrictRadialPrefix (radialGridEnd a n Δ) u
          (wienerCompactPinnedRadius (radialGridEnd a n Δ + u) B)))
      ∂radialWienerCoordinatesLaw) =
      ∫⁻ p in radialGridDensitySupport n, radialPinnedGridWeight a n Δ u p * F p := by
  rw [original_pinnedRadial_finiteGrid_lintegral a ha n Δ hΔ u hu F hF]
  have hHeat : Measurable (fun p : RadialGridData n =>
      (radialPinningHeat (radialGridEnd a n Δ + u) 0)⁻¹ *
        radialPinningHeat u (lastRadialGridHeight n p)) :=
    measurable_const.mul ((measurable_radialPinningHeat u).comp (measurable_lastRadialGridHeight n))
  rw [radialGridExpectation_eq_lintegral_density a n Δ
    (fun p => ((radialPinningHeat (radialGridEnd a n Δ + u) 0)⁻¹ *
        radialPinningHeat u (lastRadialGridHeight n p)) * F p) (hHeat.mul hF)]
  apply setLIntegral_congr_fun (measurableSet_radialGridDensitySupport n)
  intro p hp
  let x := lastRadialGridHeight n p
  let A := ENNReal.ofReal (contourGapDensity a p.1)
  let B := ∏ i : Fin n, ENNReal.ofReal (contourGapDensity (Δ i) (radialGridInteriorDistances n p i))
  let c := (radialPinningHeat (radialGridEnd a n Δ + u) 0)⁻¹
  change (A * B * ENNReal.ofReal x) * ((c * radialPinningHeat u x) * F p) =
    (c * (A * B * ENNReal.ofReal (contourGapDensity u x))) * F p
  calc
    _ = (c * (A * B * (ENNReal.ofReal x * radialPinningHeat u x))) * F p := by ac_rfl
    _ = _ := by
      rw [radialPinningHeat_mul_height_eq_contourGapDensity u x
        (lastRadialGridHeight_pos_of_mem_support n p hp)]

end WP.V5.Brownian.MeasuredReroot
