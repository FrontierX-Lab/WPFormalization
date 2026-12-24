import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarRootedUnitHeightReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialOrderedClockReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalOrderStatisticMeasurability

/-! The exact original finite sample expectations viewed on the underlying continuous
scalar and radial paths, with a common probability law for each sample size. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Circle := AddCircle (1 : ℝ)

/-- The genuine original unconditioned scalar bridge on the physical real unit interval. -/
def originalUnitScalarPathLaw : Measure C(Time, ℝ) :=
  (ordinaryScalarBridgeMeasure 1 0 0).map (originalScalarUnitPath 1 rfl)

theorem map_originalScalarUnitPath_law (T : ℝ≥0) (hT : T = 1) :
    (ordinaryScalarBridgeMeasure T 0 0).map (originalScalarUnitPath T hT) =
      originalUnitScalarPathLaw := by
  subst T
  rfl

private theorem measurable_originalScalarUnitMinimumTime :
    Measurable originalScalarUnitMinimumTime := by
  let f := (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0)
  have hF : Measurable (fun p : C(Time, ℝ) =>
      (f (actualArityBridgeCircularMinimum p) : ℝ)) :=
    measurable_subtype_coe.comp (f.measurable.comp measurable_actualArityBridgeCircularMinimum)
  exact Measurable.subtype_mk hF

private theorem measurable_originalClockRotate :
    Measurable (fun p : ℝ × ℝ => originalClockRotate p.1 p.2) := by
  unfold originalClockRotate
  exact (measurable_snd.sub measurable_fst).ite
    (measurableSet_le measurable_fst measurable_snd)
    ((measurable_snd.add measurable_const).sub measurable_fst)

/-- Observe the actual minimum-rooted scalar unit path at its actual sorted rotated
clock, keeping the original scalar time-zero anchor. -/
def observeOriginalRootedScalarHeights (n : ℕ) (p : C(Time, ℝ) × (Fin n → ℝ)) :
    Fin (n + 1) → ℝ :=
  readOriginalRootedScalarClockHeights n (Fin.cons 0 p.2)
    (originalScalarUnitMinimumTime p.1) p.1

set_option maxHeartbeats 800000 in
-- The observation combines a measurable minimum, finite sorting, and path evaluation.
theorem measurable_observeOriginalRootedScalarHeights (n : ℕ) :
    Measurable (observeOriginalRootedScalarHeights n) := by
  let e (p : C(Time, ℝ) × (Fin n → ℝ)) := originalScalarUnitMinimumTime p.1
  have he : Measurable e := measurable_originalScalarUnitMinimumTime.comp measurable_fst
  have ha : Measurable (fun p : C(Time, ℝ) × (Fin n → ℝ) => (e p).val) :=
    measurable_subtype_coe.comp he
  have hu (i : Fin (n + 1)) : Measurable
      (fun p : C(Time, ℝ) × (Fin n → ℝ) => @Fin.cons n (fun _ : Fin (n + 1) => ℝ) 0 p.2 i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_const
    · exact (measurable_pi_apply j).comp measurable_snd
  have hShift : Measurable (fun p : C(Time, ℝ) × (Fin n → ℝ) =>
      originalClockRotate (e p).val ∘ (Fin.cons 0 p.2)) :=
    measurable_pi_iff.mpr fun i => measurable_originalClockRotate.comp (ha.prodMk (hu i))
  have hSort := (measurable_sortedOriginalUniformTimes (n + 1)).comp hShift
  have hA : Measurable (fun p : C(Time, ℝ) × (Fin n → ℝ) =>
      ((e p).val : Circle)) := (AddCircle.continuous_mk' 1).measurable.comp ha
  have hP : Measurable (fun p : C(Time, ℝ) × (Fin n → ℝ) =>
      actualArityBridgeCircularRotation p.1 ((e p).val : Circle)) :=
    continuous_actualArityBridgeCircularRotation.measurable.comp (measurable_fst.prodMk hA)
  refine measurable_pi_iff.mpr fun i => ?_
  have hT : Measurable (fun p : C(Time, ℝ) × (Fin n → ℝ) =>
      projIcc 0 1 zero_le_one
        (sortedOriginalUniformTimes (n + 1) (originalClockRotate (e p).val ∘ Fin.cons 0 p.2) i)) :=
    continuous_projIcc.measurable.comp ((measurable_pi_apply i).comp hSort)
  exact continuous_eval.measurable.comp (hP.prodMk hT)

/-- At an actual ordered scalar clock, the native minimum-rooted grid heights and the
actual path observations on the scalar unit path agree in expectation. -/
theorem originalFixedScalarGridRootedHeights_lintegral (n : ℕ)
    (v : Fin n → ℝ) (hv : v ∈ originalOrderedClockTimes 1 n)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let Δ := originalClockNNGrid n 1 v
    (∫⁻ p, originalRootedBridgeGridTest n (F ∘ radialGridHeights n)
      (discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p))
        ∂ordinaryScalarBridgeMeasure (scalarGridDuration n Δ) 0 0) =
      ∫⁻ e, F (observeOriginalRootedScalarHeights n (e, v)) ∂originalUnitScalarPathLaw := by
  intro Δ
  let T := scalarGridDuration n Δ
  have hΔ : ∀ i, 0 < Δ i := originalClockNNGrid_pos n zero_lt_one hv
  have hT : T = 1 := by
    rw [show T = scalarGridDuration n (originalClockNNGrid n 1 v) from rfl,
      scalarGridDuration_originalClockNNGrid n zero_lt_one hv, Real.toNNReal_one]
  have hMeas : Measurable (fun e : C(Time, ℝ) => F (observeOriginalRootedScalarHeights n (e, v))) :=
    hF.comp ((measurable_observeOriginalRootedScalarHeights n).comp measurable_prodMk_right)
  rw [← map_originalScalarUnitPath_law T hT, lintegral_map hMeas
    (measurable_originalScalarUnitPath T hT)]
  have hInit := ordinaryScalarBridgeMeasure_initial_ae T 0 0
  have hEnd := ordinaryScalarBridgeMeasure_terminal_ae T (by rw [hT]; norm_num) 0 0
  have hClock := ordinaryScalarBridgeGrid_ae_cyclic_support_and_distinct n Δ hΔ
  apply lintegral_congr_ae
  filter_upwards [hInit, hEnd, hClock] with p hp₀ hp₁ hpG
  apply Eq.trans (originalRootedBridgeGridTest_read_actual_heights n Δ hΔ hT p ?_ ?_
    hpG.1 hpG.2 F)
  · unfold observeOriginalRootedScalarHeights
    rw [scalarClosedClockAnchors_of_originalOrderedClock n zero_lt_one hv]
  · have he : scalarGridAnchorTime n Δ 0 = ⟨0, mem_Iic.mpr zero_le⟩ :=
      Subtype.ext (scalarGridElapsed_zero n Δ)
    exact he.symm ▸ hp₀
  · have he : scalarGridAnchorTime n Δ (Fin.last (n + 1)) = ⟨T, mem_Iic.mpr le_rfl⟩ :=
      Subtype.ext (scalarGridElapsed_last n Δ)
    exact he.symm ▸ hp₁

private theorem measurable_radialGridHeights (n : ℕ) : Measurable (radialGridHeights n) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd.fst

/-- At the actual ordered radial clock, the native grid height test is the same
expectation as observing the original continuous normalized radial lifetime. -/
theorem originalFixedRadialGridHeights_lintegral (n : ℕ)
    (v : Fin (n + 1) → ℝ) (hv : v ∈ originalOrderedClockTimes 1 (n + 1))
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let W := originalClockNNGrid (n + 1) 1 v
    let a := W 0
    let Δ : Fin n → ℝ≥0 := fun i => W i.castSucc.succ
    let u := W (Fin.last (n + 1))
    (∫⁻ B, F (radialGridHeights n (readPinnedRadialGrid a n Δ u B)) ∂radialWienerCoordinatesLaw) =
      ∫⁻ e, F (fun i => e (v i)) ∂normalizedExcursionRadialBridgeLaw.toMeasure := by
  intro W a Δ u
  let G := F ∘ radialGridHeights n
  have hG : Measurable G := hF.comp (measurable_radialGridHeights n)
  change (∫⁻ B, G (readPinnedRadialGrid a n Δ u B) ∂radialWienerCoordinatesLaw) = _
  rw [originalPinnedRadialGrid_eq_readOriginalOrderedClock n v hv G hG]
  refine lintegral_congr fun e => congrArg F ?_
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

end WP.V5.Brownian.MeasuredReroot
