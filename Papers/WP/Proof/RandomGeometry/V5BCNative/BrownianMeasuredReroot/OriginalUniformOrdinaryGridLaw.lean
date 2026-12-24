import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalOrderedClockGapIntegral
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarGridPhysicalGapProduct

/-! Observe the genuine ordinary scalar bridge at a grid of strictly ordered clock times,
then integrate out their actual physical durations. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener

private abbrev V (n : ℕ) := Fin n → ℝ

/-- Nonnegative physical durations associated with an actual ordered clock. -/
def originalClockNNGrid (n : ℕ) (T : ℝ) (u : V n) : Fin (n + 1) → ℝ≥0 :=
  fun i => (originalClockGaps n T u i).toNNReal

theorem originalClockNNGrid_pos (n : ℕ) {T : ℝ} (hT : 0 < T) {u : V n}
    (hu : u ∈ originalOrderedClockTimes T n) (i : Fin (n + 1)) :
    0 < originalClockNNGrid n T u i :=
  Real.toNNReal_pos.mpr (originalClockGaps_pos n hT hu i)

theorem scalarGridDuration_eq_sum (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0) :
    scalarGridDuration n Δ = ∑ i, Δ i := by
  induction n with
  | zero => simp [scalarGridDuration]
  | succ n ih => rw [scalarGridDuration, ih, Fin.sum_univ_castSucc Δ]

theorem scalarGridDuration_originalClockNNGrid (n : ℕ) {T : ℝ} (hT : 0 < T) {u : V n}
    (hu : u ∈ originalOrderedClockTimes T n) :
    scalarGridDuration n (originalClockNNGrid n T u) = T.toNNReal := by
  rw [scalarGridDuration_eq_sum]
  apply NNReal.eq
  push_cast
  simp only [originalClockNNGrid,
    Real.coe_toNNReal _ (originalClockGaps_pos n hT hu _).le, sum_originalClockGaps,
    Real.coe_toNNReal T hT.le]

private theorem measurable_originalScalarGridFullHeights (n : ℕ) (x y : ℝ) (i : Fin (n + 2)) :
    Measurable (fun p : OrdinaryBridgeClosedGrid n => originalScalarGridFullHeights n x y p i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_const
  · change Measurable (fun p : OrdinaryBridgeClosedGrid n => (Fin.snoc p.1 y : V (n+1)) j)
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.snoc_last]
      exact measurable_const
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply k).comp measurable_fst

theorem measurableSet_originalScalarGridSupport (n : ℕ) (x y : ℝ) :
    MeasurableSet (originalScalarGridSupport n x y) := by
  have h : originalScalarGridSupport n x y = ⋂ i : Fin (n + 1),
      {p : OrdinaryBridgeClosedGrid n | p.2 i < min
        (originalScalarGridFullHeights n x y p i.castSucc)
        (originalScalarGridFullHeights n x y p i.succ)} := by
    ext p
    simp only [originalScalarGridSupport, mem_ofPred_eq, mem_iInter]
  rw [h]
  refine MeasurableSet.iInter fun i =>
    measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
    ((measurable_originalScalarGridFullHeights n x y i.castSucc).min
      (measurable_originalScalarGridFullHeights n x y i.succ))

theorem measurable_originalScalarGridGapLengths (n : ℕ) (x y : ℝ) :
    Measurable (originalScalarGridGapLengths n x y) := by
  exact measurable_pi_iff.mpr fun i =>
    ((measurable_originalScalarGridFullHeights n x y i.castSucc).add
      (measurable_originalScalarGridFullHeights n x y i.succ)).sub
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))

set_option maxHeartbeats 600000 in
-- Fubini elaborates the dependent clock coordinates under two restricted measures.
/-- Integrate a jointly measurable density product over all original ordered times
while retaining a measurable test of a separate physical-grid observation. -/
theorem original_orderedClockGapProduct_lintegral_swap {A : Type*} [MeasureSpace A]
    [SFinite (volume : Measure A)] (E : Set A) (hE : MeasurableSet E)
    (n : ℕ) (T : ℝ) (d : A → V (n + 1)) (hd : Measurable d)
    (F : A → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u in originalOrderedClockTimes T n, ∫⁻ p in E,
      originalClockGapProduct n T (d p) u * F p) =
      ∫⁻ p in E, contourGapTimeSimplex T (List.ofFn (d p)) * F p := by
  have hMap : Measurable (fun q : V n × A => (T, q.1, d q.2)) :=
    measurable_const.prodMk (measurable_fst.prodMk (hd.comp measurable_snd))
  have hProd : Measurable (fun q : V n × A => originalClockGapProduct n T (d q.2) q.1) := by
    change Measurable ((fun q : ℝ × V n × V (n+1) =>
      originalClockGapProduct n q.1 q.2.2 q.2.1) ∘ fun q : V n × A => (T, q.1, d q.2))
    exact (measurable_originalClockGapProduct n).comp hMap
  rw [lintegral_lintegral_swap (hProd.mul (hF.comp measurable_snd)).aemeasurable]
  refine setLIntegral_congr_fun hE fun p _ => ?_
  have hD : Measurable (originalClockGapProduct n T (d p)) := by
    change Measurable ((fun q : V n × A => originalClockGapProduct n T (d q.2) q.1) ∘
      fun u => (u, p))
    exact hProd.comp measurable_prodMk_right
  rw [lintegral_mul_const _ hD, original_orderedClockGapProduct_lintegral]

/-- The integrated real original closed scalar bridge grid has the exact original signed
gap convolution law, with the original endpoint transition as normalization. -/
theorem original_uniformOrdinaryBridgeGrid_lintegral (n : ℕ)
    (F : OrdinaryBridgeClosedGrid n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u in originalOrderedClockTimes 1 n,
      let Δ := originalClockNNGrid n 1 u
      gaussianPDF 0 1 0 * (∫⁻ p,
        F (discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p))
          ∂ordinaryScalarBridgeMeasure (scalarGridDuration n Δ) 0 0)) =
      ∫⁻ p in originalScalarGridSupport n 0 0,
        contourGapTimeSimplex 1 (List.ofFn (originalScalarGridGapLengths n 0 0 p)) * F p := by
  let E := originalScalarGridSupport n 0 0
  let d := originalScalarGridGapLengths n 0 0
  have hE : MeasurableSet E := measurableSet_originalScalarGridSupport _ _ _
  have hd : Measurable d := measurable_originalScalarGridGapLengths _ _ _
  refine Eq.trans ?_ (original_orderedClockGapProduct_lintegral_swap E hE n 1 d hd F hF)
  refine setLIntegral_congr_fun (measurableSet_originalOrderedClockTimes 1 n) fun u hu => ?_
  let Δ := originalClockNNGrid n 1 u
  have hΔ : ∀ i, 0 < Δ i := originalClockNNGrid_pos n zero_lt_one hu
  have hSum : scalarGridDuration n Δ = 1 := by
    rw [scalarGridDuration_originalClockNNGrid n zero_lt_one hu, Real.toNNReal_one]
  have hPDF : gaussianPDF 0 (scalarGridDuration n Δ) 0 = gaussianPDF 0 1 0 := by rw [hSum]
  change gaussianPDF 0 1 0 * (∫⁻ p,
    F (discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p))
      ∂ordinaryScalarBridgeMeasure (scalarGridDuration n Δ) 0 0) = _
  rw [← hPDF, original_ordinaryScalarBridge_finiteGrid_joint_lintegral n Δ hΔ 0 0 F hF,
    ← lintegral_indicator hE]
  refine lintegral_congr fun p => ?_
  rw [ordinaryBridgeGridWeight_eq_physicalGapProduct]
  by_cases hp : p ∈ E
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    rfl
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, zero_mul]

end WP.V5.Brownian.MeasuredReroot
