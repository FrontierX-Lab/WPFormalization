import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalBridgeRadialGridDensityComparison

/-! Match the original scalar bridge grid rooted in its minimum gap with the original
pinned radial bridge grid, including the exact order statistic factors. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener WP.V5.Brownian.TangentCoding

private def originalGridWinnerSet (n : ℕ) (j : Fin (n + 1)) :
    Set (OrdinaryBridgeClosedGrid n) :=
  ordinaryBridgeWinnerInOrder n (ordinaryBridgeWinnerRotation n j)

private def originalGridWinnerTest (n : ℕ) (j : Fin (n + 1)) (F : RadialGridData n → ℝ≥0∞) :
    OrdinaryBridgeClosedGrid n → ℝ≥0∞ :=
  (originalGridWinnerSet n j).indicator (F ∘ rootOrdinaryBridgeGrid n
    (ordinaryBridgeWinnerRotation n j))

private theorem measurable_originalGridWinnerTest (n : ℕ) (j : Fin (n + 1))
    (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    Measurable (originalGridWinnerTest n j F) :=
  (hF.comp (measurePreserving_rootOrdinaryBridgeGrid n _).measurable).indicator
    (measurableSet_ordinaryBridgeWinnerInOrder n _)

/-- The test of the scalar grid after the actual minimum has been moved to its boundary.
On signed observations with strict minima the test reads the unique winning rotation. -/
def originalRootedBridgeGridTest (n : ℕ) (F : RadialGridData n → ℝ≥0∞)
    (p : OrdinaryBridgeClosedGrid n) : ℝ≥0∞ :=
  ∑ j : Fin (n + 1), originalGridWinnerTest n j F p

theorem measurable_originalRootedBridgeGridTest (n : ℕ)
    (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    Measurable (originalRootedBridgeGridTest n F) :=
  Finset.measurable_sum _ fun j _ => measurable_originalGridWinnerTest n j F hF

theorem originalRootedBridgeGridTest_of_winner (n : ℕ) (j : Fin (n + 1))
    (F : RadialGridData n → ℝ≥0∞) {p : OrdinaryBridgeClosedGrid n}
    (hp : p ∈ ordinaryBridgeWinnerInOrder n (ordinaryBridgeWinnerRotation n j)) :
    originalRootedBridgeGridTest n F p =
      F (rootOrdinaryBridgeGrid n (ordinaryBridgeWinnerRotation n j) p) := by
  classical
  unfold originalRootedBridgeGridTest
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hp _
  · intro k _ hk
    have hj := (ordinaryBridgeWinnerInOrder_rotation_iff n j p).1 hp
    refine Set.indicator_of_notMem (fun h => ?_) _
    have hk' := (ordinaryBridgeWinnerInOrder_rotation_iff n k p).1 h
    exact (not_lt_of_ge (hj.2 k hk).le) (hk'.2 j (Ne.symm hk))
  · intro he
    exact (he (Finset.mem_univ j)).elim

/-- Original scalar grid observation integral after rooting each sample in the actual
winning gap. The strictly ordered physical times retain their Lebesgue density here. -/
def originalUniformRootedScalarGrid (n : ℕ) (F : RadialGridData n → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u in originalOrderedClockTimes 1 n,
    let Δ := originalClockNNGrid n 1 u
    ∫⁻ p, originalRootedBridgeGridTest n F
      (discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p))
      ∂ordinaryScalarBridgeMeasure (scalarGridDuration n Δ) 0 0

/-- Original normalized pinned radial grid on the actual strictly ordered physical times. -/
def originalUniformPinnedRadialGrid (n : ℕ) (F : RadialGridData n → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v in originalOrderedClockTimes 1 (n + 1),
    let W := originalClockNNGrid (n + 1) 1 v
    let a := W 0
    let Δ := fun i : Fin n => W i.castSucc.succ
    let u := W (Fin.last (n + 1))
    ∫⁻ B, F (readCompactRadialGrid a n Δ
      (restrictRadialPrefix (radialGridEnd a n Δ) u
        (wienerCompactPinnedRadius (radialGridEnd a n Δ + u) B))) ∂radialWienerCoordinatesLaw

private theorem measurable_scalarSimplexWeighted (n : ℕ) :
    Measurable (fun p : OrdinaryBridgeClosedGrid n =>
      (2 : ℝ≥0∞) ^ n *
        ENNReal.ofReal (contourGapDensity 1 (ordinaryBridgeClosedGridGapSum n p))) := by
  have hL : Measurable (ordinaryBridgeClosedGridGapSum n) := by
    change Measurable (fun p : OrdinaryBridgeClosedGrid n =>
      ordinaryBridgeClosedGridGapSum n p)
    simp_rw [← sum_originalScalarGridGapLengths_zero]
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp
      (measurable_originalScalarGridGapLengths n 0 0)
  have hD : Measurable (fun L : ℝ => ENNReal.ofReal (contourGapDensity 1 L)) := by
    unfold contourGapDensity gaussianPDFReal
    fun_prop
  exact measurable_const.mul (hD.comp hL)

private theorem scalarGridSimplex_eq_on_support (n : ℕ) (p : OrdinaryBridgeClosedGrid n)
    (hp : p ∈ originalScalarGridSupport n 0 0) :
    contourGapTimeSimplex 1 (List.ofFn (originalScalarGridGapLengths n 0 0 p)) =
      (2 : ℝ≥0∞) ^ n *
        ENNReal.ofReal (contourGapDensity 1 (ordinaryBridgeClosedGridGapSum n p)) := by
  rw [contourGapTimeSimplex_eq 1 zero_lt_one _ (by simp)]
  · rw [List.sum_ofFn, sum_originalScalarGridGapLengths_zero]
    simp only [List.length_ofFn, Nat.add_sub_cancel, Real.toNNReal_one]
    rfl
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact originalScalarGridGapLengths_pos _ _ _ hp i

private theorem scalarGrid_rooted_density_sum (n : ℕ) (F : RadialGridData n → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ p in originalScalarGridSupport n 0 0,
      contourGapTimeSimplex 1 (List.ofFn (originalScalarGridGapLengths n 0 0 p)) *
        originalRootedBridgeGridTest n F p) =
      ∑ j : Fin (n + 1), ∫⁻ p in originalGridWinnerSet n j,
        contourGapTimeSimplex 1 (List.ofFn (originalScalarGridGapLengths n 0 0 p)) *
          F (rootOrdinaryBridgeGrid n (ordinaryBridgeWinnerRotation n j) p) := by
  let E := originalScalarGridSupport n 0 0
  let A (p : OrdinaryBridgeClosedGrid n) :=
    (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (contourGapDensity 1 (ordinaryBridgeClosedGridGapSum n p))
  have hA : Measurable A := measurable_scalarSimplexWeighted n
  let H (j : Fin (n + 1)) (p : OrdinaryBridgeClosedGrid n) := A p * originalGridWinnerTest n j F p
  have hH (j : Fin (n + 1)) : Measurable (H j) :=
    hA.mul (measurable_originalGridWinnerTest n j F hF)
  have hE : MeasurableSet E := measurableSet_originalScalarGridSupport n 0 0
  have hBridge (j : Fin (n + 1)) :
      originalGridWinnerSet n j ⊆ E := by
    intro p hp
    change p ∈ originalScalarGridSupport n 0 0
    rw [originalScalarGridSupport_zero_eq_cyclic]
    exact ((ordinaryBridgeWinnerInOrder_rotation_iff n j p).1 hp).1
  calc
    _ = ∫⁻ p in E, ∑ j : Fin (n + 1), H j p := by
      refine setLIntegral_congr_fun hE fun p hp => ?_
      rw [scalarGridSimplex_eq_on_support n p hp, originalRootedBridgeGridTest, Finset.mul_sum]
    _ = ∑ j : Fin (n + 1), ∫⁻ p in E, H j p := lintegral_finsetSum _ fun j _ => hH j
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      let S := originalGridWinnerSet n j
      let f := F ∘ rootOrdinaryBridgeGrid n (ordinaryBridgeWinnerRotation n j)
      have hS : MeasurableSet S := measurableSet_ordinaryBridgeWinnerInOrder n _
      calc
        _ = ∫⁻ p in E, S.indicator (fun q => A q * f q) p := by
          apply lintegral_congr
          intro p
          by_cases hp : p ∈ S
          · change A p * S.indicator f p = _
            rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
          · change A p * S.indicator f p = _
            rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
        _ = ∫⁻ p in S, A p * f p := by
          rw [lintegral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr (hBridge j)]
        _ = _ := by
          refine setLIntegral_congr_fun hS fun p hp => ?_
          rw [scalarGridSimplex_eq_on_support n p (hBridge j hp)]
          rfl

/-- The original signed-grid and pinned radial-grid expectations agree after the actual
ordered-time factorials are applied. The signed grid includes its designated time-zero
anchor and the radial grid uses one additional independent ordered sample. -/
theorem original_uniformRootedScalarGrid_eq_pinnedRadialGrid (n : ℕ)
    (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    (n.factorial : ℝ≥0∞) * originalUniformRootedScalarGrid n F =
      ((n + 1).factorial : ℝ≥0∞) * originalUniformPinnedRadialGrid n F := by
  let γ := gaussianPDF 0 1 0
  let κ := radialPinningHeat 1 0
  let R := ∫⁻ p in radialGridDensitySupport n,
      contourGapTimeSimplex 1 (List.ofFn (originalRadialGridGapLengths n p)) * F p
  have hGamma : γ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 0 one_ne_zero)).ne'
  have hGammaFinite : γ ≠ ∞ := ENNReal.ofReal_ne_top
  have hK : κ = 2 * γ := by
    unfold κ radialPinningHeat γ gaussianPDF
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    norm_num
  have hKNonzero : κ ≠ 0 := by rw [hK]; exact mul_ne_zero (by norm_num) hGamma
  have hKFinite : κ ≠ ∞ := ENNReal.ofReal_ne_top
  have hOrd : κ * originalUniformRootedScalarGrid n F = (n + 1 : ℝ≥0∞) * R := by
    have hWeighted : γ * originalUniformRootedScalarGrid n F =
        ∑ j : Fin (n + 1), ∫⁻ p in originalGridWinnerSet n j,
          contourGapTimeSimplex 1 (List.ofFn (originalScalarGridGapLengths n 0 0 p)) *
            F (rootOrdinaryBridgeGrid n (ordinaryBridgeWinnerRotation n j) p) := by
      unfold originalUniformRootedScalarGrid
      rw [← lintegral_const_mul' _ _ hGammaFinite,
        original_uniformOrdinaryBridgeGrid_lintegral n _
          (measurable_originalRootedBridgeGridTest n F hF)]
      exact scalarGrid_rooted_density_sum n F hF
    rw [hK, mul_assoc, hWeighted, Finset.mul_sum]
    simp_rw [originalGridWinnerSet, original_scalarRadialGrid_winner_simplex_lintegral n _ F hF]
    simp [R, nsmul_eq_mul]
  have hRad : κ * originalUniformPinnedRadialGrid n F = R := by
    unfold originalUniformPinnedRadialGrid
    rw [original_uniformRadialGrid_lintegral n F hF]
    have hInvFinite : κ⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hKNonzero
    have hFubini :
        (∫⁻ p in radialGridDensitySupport n, contourGapTimeSimplex 1
          (List.ofFn (originalRadialGridGapLengths n p)) * (κ⁻¹ * F p)) =
          κ⁻¹ * R := by
      rw [← lintegral_const_mul' _ _ hInvFinite]
      exact lintegral_congr fun p => by ac_rfl
    change κ * (∫⁻ p in radialGridDensitySupport n, contourGapTimeSimplex 1
      (List.ofFn (originalRadialGridGapLengths n p)) * (κ⁻¹ * F p)) = _
    rw [hFubini, ← mul_assoc, ENNReal.mul_inv_cancel hKNonzero hKFinite, one_mul]
  have hWeighted :
      κ * ((n.factorial : ℝ≥0∞) * originalUniformRootedScalarGrid n F) =
        κ * (((n + 1).factorial : ℝ≥0∞) * originalUniformPinnedRadialGrid n F) := by
    calc
      _ = (n.factorial : ℝ≥0∞) * (κ * originalUniformRootedScalarGrid n F) := by ac_rfl
      _ = ((n + 1).factorial : ℝ≥0∞) * R := by
        rw [hOrd, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ac_rfl
      _ = _ := by rw [← hRad]; ac_rfl
  have hCancel (x : ℝ≥0∞) : κ⁻¹ * (κ * x) = x := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hKNonzero hKFinite, one_mul]
  exact (hCancel _).symm.trans ((congrArg (κ⁻¹ * ·) hWeighted).trans (hCancel _))

end WP.V5.Brownian.MeasuredReroot
