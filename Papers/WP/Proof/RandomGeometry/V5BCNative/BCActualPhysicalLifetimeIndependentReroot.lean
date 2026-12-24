import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourPathLaw

/-! The published normalized lifetime is invariant under an independent
physical contour phase with any probability law. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped unitInterval ENNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

private theorem measurable_jointContourRotate (t : I) :
    Measurable (fun r : I => (finiteContourRotate r t : ℝ)) := by
  change Measurable (fun r : I => if (r : ℝ) + (t : ℝ) ≤ 1 then (r : ℝ) + t else (r : ℝ) + t - 1)
  have hs : Measurable (fun r : I => (r : ℝ) + (t : ℝ)) := measurable_subtype_coe.add_const _
  exact hs.ite (measurableSet_le hs measurable_const) (hs.sub_const _)

/-- The original lifetime recoding is jointly measurable in the physical
root phase and the real-time lifetime, including its cemetery convention. -/
theorem measurable_recodeUnitContourLifetime_joint :
    Measurable (fun z : I × C(ℝ, ℝ) => recodeUnitContourLifetime z.1 z.2) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let a : I := projIcc 0 1 zero_le_one t
  let s : Set (I × C(ℝ, ℝ)) := Prod.snd ⁻¹' rootedUnitContourLifetimes
  have hs : MeasurableSet s := measurable_snd measurableSet_rootedUnitContourLifetimes
  let F (z : I × C(ℝ, ℝ)) := intervalLabelCost z.2 z.1 (finiteContourRotate z.1 a)
  have hF : Measurable F := continuous_intervalLabelCost.measurable.comp
    (measurable_snd.prodMk ((measurable_subtype_coe.comp measurable_fst).prodMk
      ((measurable_jointContourRotate a).comp measurable_fst)))
  have hEval : (fun z : I × C(ℝ, ℝ) => recodeUnitContourLifetime z.1 z.2 t) =
      s.piecewise F (fun _ => 0) := by
    funext z
    by_cases h : z ∈ s
    · rw [recodeUnitContourLifetime, dite_eq_left (show z.2 ∈ rootedUnitContourLifetimes from h)]
      simp only [Set.piecewise, h, ite_true]
      change rotatedUnitContourLabels z.1 (intervalLabelCost z.2 z.1) a = F z
      exact rotatedUnitContourLabels_apply z.1 _ a
    · rw [recodeUnitContourLifetime, dite_eq_right (show z.2 ∉ rootedUnitContourLifetimes from h)]
      simp only [Set.piecewise, h, ite_false]
      rfl
  rw [hEval]
  exact Measurable.piecewise hs hF measurable_const

/-- Integrating the actual fixed-time invariance of the published
normalized excursion gives invariance at an independent contour phase. -/
theorem normalizedExcursionRadialBridgeLaw_independent_recode (μ : ProbabilityMeasure I) :
    (μ.toMeasure.prod normalizedExcursionRadialBridgeLaw.toMeasure).map
        (fun z : I × C(ℝ, ℝ) => recodeUnitContourLifetime z.1 z.2) =
      normalizedExcursionRadialBridgeLaw.toMeasure := by
  ext A hA
  rw [Measure.map_apply measurable_recodeUnitContourLifetime_joint hA,
    Measure.prod_apply (measurable_recodeUnitContourLifetime_joint hA)]
  have h (r : I) : normalizedExcursionRadialBridgeLaw.toMeasure
      (Prod.mk r ⁻¹' ((fun z : I × C(ℝ, ℝ) => recodeUnitContourLifetime z.1 z.2) ⁻¹' A)) =
        normalizedExcursionRadialBridgeLaw.toMeasure A := by
    change normalizedExcursionRadialBridgeLaw.toMeasure (recodeUnitContourLifetime r ⁻¹' A) = _
    rw [← Measure.map_apply (measurable_recodeUnitContourLifetime r) hA,
      normalizedExcursionRadialBridgeLaw_recode_law]
  simp_rw [h, lintegral_const, measure_univ, mul_one]

end WP.V5.Brownian.MeasuredReroot
