import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformRadialGridLaw

/-! After integration over the real ordered clocks, compare ordinary scalar
and radial contour grid density on every original winning branch. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private theorem ordinaryBridgeFullHeight_left (n : ℕ) (p : OrdinaryBridgeClosedGrid n)
    (i : Fin (n + 1)) :
    originalScalarGridFullHeights n 0 0 p i.castSucc = ordinaryBridgeClosedHeights n p i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have h : j.succ.castSucc = j.castSucc.succ := rfl
    rw [h]
    simp [originalScalarGridFullHeights, ordinaryBridgeClosedHeights, Fin.snoc_castSucc]

private theorem ordinaryBridgeFullHeight_right (n : ℕ) (p : OrdinaryBridgeClosedGrid n)
    (i : Fin (n + 1)) :
    originalScalarGridFullHeights n 0 0 p i.succ =
      ordinaryBridgeClosedHeights n p (finRotate (n + 1) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.succ_last, finRotate_last, originalScalarGridFullHeights]
    rw [← Fin.succ_last n, Fin.cons_succ, Fin.snoc_last]
    rfl
  · have hj : j.castSucc.succ = j.succ.castSucc := rfl
    have hRotate : finRotate (n + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [hj, ordinaryBridgeFullHeight_left, hRotate]

theorem originalScalarGridSupport_zero_eq_cyclic (n : ℕ) :
    originalScalarGridSupport n 0 0 = ordinaryBridgeCyclicSupport n := by
  ext p
  simp only [originalScalarGridSupport, ordinaryBridgeCyclicSupport, mem_ofPred_eq,
    ordinaryBridgeFullHeight_left, ordinaryBridgeFullHeight_right]

theorem sum_originalScalarGridGapLengths_zero (n : ℕ) (p : OrdinaryBridgeClosedGrid n) :
    (∑ i, originalScalarGridGapLengths n 0 0 p i) = ordinaryBridgeClosedGridGapSum n p := by
  rw [Fin.sum_univ_castSucc]
  simp only [originalScalarGridGapLengths, ordinaryBridgeFullHeight_left,
    ordinaryBridgeFullHeight_right, finRotate_last, ordinaryBridgeClosedGridGapSum]
  have hRotate (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp only [hRotate, ordinaryBridgeClosedHeights, Fin.cons_zero, add_zero]

theorem originalScalarGridGapLengths_pos (n : ℕ) (x y : ℝ) {p : OrdinaryBridgeClosedGrid n}
    (hp : p ∈ originalScalarGridSupport n x y) (i : Fin (n + 1)) :
    0 < originalScalarGridGapLengths n x y p i := by
  have hi := lt_min_iff.mp (hp i)
  unfold originalScalarGridGapLengths
  linarith [hi.1, hi.2]

theorem originalRadialGridGapLengths_pos (n : ℕ) {p : RadialGridData n}
    (hp : p ∈ radialGridDensitySupport n) (i : Fin (n + 2)) :
    0 < originalRadialGridGapLengths n p i := by
  have hh (i : Fin (n + 1)) : 0 < radialGridHeights n p i := by
    refine Fin.cases hp.1 (fun j => ?_) i
    obtain ⟨hm, _, h⟩ := (show 0 < p.2.2 j ∧ p.2.2 j < radialGridHeights n p j.castSucc ∧
      p.2.2 j < radialGridHeights n p j.succ from
      ⟨(hp.2 j).1, lt_min_iff.mp (hp.2 j).2⟩)
    exact hm.trans h
  refine Fin.cases hp.1 (fun j => ?_) i
  change 0 < (Fin.snoc (radialGridInteriorDistances n p) (lastRadialGridHeight n p) :
    Fin (n + 1) → ℝ) j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.snoc_last]
    cases n with
    | zero => exact hp.1
    | succ n =>
      have h := hh ((Fin.last n).succ)
      exact h
  · rw [Fin.snoc_castSucc]
    have h := lt_min_iff.mp (hp.2 k).2
    unfold radialGridInteriorDistances
    linarith [h.1, h.2]

private def totalGapWeight (L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (contourGapDensity 1 L)

private theorem measurable_totalGapWeight : Measurable totalGapWeight := by
  unfold totalGapWeight contourGapDensity gaussianPDFReal
  fun_prop

private theorem scalarGrid_timeSimplex (n : ℕ) (p : OrdinaryBridgeClosedGrid n)
    (hp : p ∈ originalScalarGridSupport n 0 0) :
    contourGapTimeSimplex 1 (List.ofFn (originalScalarGridGapLengths n 0 0 p)) =
      (2 : ℝ≥0∞) ^ n * totalGapWeight (ordinaryBridgeClosedGridGapSum n p) := by
  rw [contourGapTimeSimplex_eq _ zero_lt_one]
  · rw [List.sum_ofFn, sum_originalScalarGridGapLengths_zero]
    simp only [List.length_ofFn, Nat.add_sub_cancel, Real.toNNReal_one]
    rfl
  · simp
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact originalScalarGridGapLengths_pos _ _ _ hp i

private theorem radialGrid_timeSimplex (n : ℕ) (p : RadialGridData n)
    (hp : p ∈ radialGridDensitySupport n) :
    contourGapTimeSimplex 1 (List.ofFn (originalRadialGridGapLengths n p)) =
      (2 : ℝ≥0∞) ^ (n + 1) * totalGapWeight (radialClosedGridGapSum n p) := by
  rw [contourGapTimeSimplex_eq _ zero_lt_one]
  · rw [List.sum_ofFn, sum_originalRadialGridGapLengths]
    simp only [List.length_ofFn, Real.toNNReal_one]
    rfl
  · simp
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact originalRadialGridGapLengths_pos _ hp i

/-- A single actual winning branch of the original scalar grid transports to the
complete positive radial grid after integrating the physical clocks. The factor two
comes from dividing the original winning gap into the two actual radial boundary gaps. -/
theorem original_scalarRadialGrid_winner_simplex_lintegral (n : ℕ) (j : Fin (n + 1))
    (F : RadialGridData n → ℝ≥0∞) (hF : Measurable F) :
    (2 : ℝ≥0∞) *
      (∫⁻ p in ordinaryBridgeWinnerInOrder n (ordinaryBridgeWinnerRotation n j),
        contourGapTimeSimplex 1 (List.ofFn (originalScalarGridGapLengths n 0 0 p)) *
          F (rootOrdinaryBridgeGrid n (ordinaryBridgeWinnerRotation n j) p)) =
      ∫⁻ q in radialGridDensitySupport n, contourGapTimeSimplex 1
        (List.ofFn (originalRadialGridGapLengths n q)) * F q := by
  let σ := ordinaryBridgeWinnerRotation n j
  let E := ordinaryBridgeWinnerInOrder n σ
  let H (p : RadialGridData n) := (2 : ℝ≥0∞) ^ n * F p
  have hH : Measurable H := measurable_const.mul hF
  have hE : MeasurableSet E := measurableSet_ordinaryBridgeWinnerInOrder _ _
  have hPow : (2 : ℝ≥0∞) ^ (n + 1) = 2 * (2 : ℝ≥0∞) ^ n := by
    rw [pow_succ, mul_comm]
  have hL :
      (∫⁻ p in E, contourGapTimeSimplex 1 (List.ofFn (originalScalarGridGapLengths n 0 0 p)) *
        F (rootOrdinaryBridgeGrid n σ p)) =
      ∫⁻ p in E, totalGapWeight (ordinaryBridgeClosedGridGapSum n p) *
        H (rootOrdinaryBridgeGrid n σ p) := by
    refine setLIntegral_congr_fun hE fun p hp => ?_
    have hs : p ∈ originalScalarGridSupport n 0 0 :=
      originalScalarGridSupport_zero_eq_cyclic n ▸
        ((ordinaryBridgeWinnerInOrder_rotation_iff n j p).1 hp).1
    rw [scalarGrid_timeSimplex n p hs]
    unfold H
    ac_rfl
  rw [hL, ordinaryBridgeCyclic_winner_weight_lintegral n j totalGapWeight
    measurable_totalGapWeight H hH]
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  refine setLIntegral_congr_fun (measurableSet_radialGridDensitySupport n) fun p hp => ?_
  rw [radialGrid_timeSimplex n p hp, hPow]
  unfold H
  ac_rfl

end WP.V5.Brownian.MeasuredReroot
