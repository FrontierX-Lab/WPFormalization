import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartCurvaturePushforward

/-! Projective curvature readout on the original two normalized short coefficient charts. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open WP.Geometry.FubiniStudy
open scoped ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- The original short coefficient pair maps to the coarse coordinate `[B²:A³]`. -/
def markedShortCoarseReadout (A B : ℂ) : OnePoint ℂ :=
  if A = 0 then OnePoint.infty else OnePoint.some (B ^ 2 / A ^ 3)

/-- The chart normalized by `A = 1` reads the square of the remaining coefficient. -/
theorem markedShortCoarseReadout_fourthChart (b : ℂ) :
    markedShortCoarseReadout 1 b = OnePoint.some (b ^ 2) := by
  simp [markedShortCoarseReadout]

/-- The coefficient readout on `B ≠ 0` uses the original reciprocal chart. -/
theorem markedShortCoarseReadout_reciprocalChart (A B : ℂ) (hB : B ≠ 0) :
    markedShortCoarseReadout A B = onePointReciprocalChart (A ^ 3 / B ^ 2) := by
  by_cases hA : A = 0
  · simp [markedShortCoarseReadout, onePointReciprocalChart, hA]
  · have hz : A ^ 3 / B ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)
    simp [markedShortCoarseReadout, onePointReciprocalChart, hA, hz, inv_div]

/-- The chart normalized by `B = 1` reads the cube in the reciprocal coordinate. -/
theorem sixthNormalizedCoarseReadout (a : ℂ) :
    markedShortCoarseReadout a 1 = onePointReciprocalChart (a ^ 3) := by
  simpa only [one_pow, div_one] using
    markedShortCoarseReadout_reciprocalChart a 1 one_ne_zero

/-- The coefficient readout respects the actual fourth and sixth rescaling weights. -/
theorem markedShortCoarseReadout_rescale (A B : ℂ) (u : ℂˣ) :
    markedShortCoarseReadout ((u : ℂ) ^ 4 * A) ((u : ℂ) ^ 6 * B) =
      markedShortCoarseReadout A B := by
  by_cases hA : A = 0
  · simp [markedShortCoarseReadout, hA]
  · rw [markedShortCoarseReadout, ite_eq_right (mul_ne_zero (pow_ne_zero _ u.ne_zero) hA),
      markedShortCoarseReadout, ite_eq_right hA]
    apply congrArg (OnePoint.some : ℂ → OnePoint ℂ)
    simp only [mul_pow, ← pow_mul]
    exact mul_div_mul_left (B ^ 2) (A ^ 3) (pow_ne_zero 12 u.ne_zero)

/-- Both normalized coefficient readouts carry the already computed curvature pushforwards. -/
theorem actualMarkedCoarseChartCurvatures :
    ((4 : ℝ≥0∞)⁻¹ • (normalizedCotangentChartMeasure 2).map
        (fun z : ℂ => markedShortCoarseReadout 1 z) =
        ENNReal.ofReal (1 / 24 : ℝ) • projectiveFSMeasure) ∧
    ((6 : ℝ≥0∞)⁻¹ • (normalizedCotangentChartMeasure 3).map
        (fun z : ℂ => markedShortCoarseReadout z 1) =
        ENNReal.ofReal (1 / 24 : ℝ) • projectiveFSMeasure) := by
  constructor
  · simp only [markedShortCoarseReadout_fourthChart]
    exact fourthChartCurvatureOnProjectiveLine_eq
  · simp only [sixthNormalizedCoarseReadout]
    exact sixthChartCurvatureOnProjectiveLine_eq

/-- The two original coefficient-chart restrictions determine the global curvature measure. -/
theorem originalMarkedCurvatureMeasure_of_coefficient_chart_restrictions
    (μ : Measure (OnePoint ℂ))
    (h₄ : μ.restrict (Set.range (OnePoint.some : ℂ → OnePoint ℂ)) =
      fourthChartCurvatureOnProjectiveLine)
    (h₆ : μ.restrict (Set.range onePointReciprocalChart) =
      sixthChartCurvatureOnProjectiveLine) :
    μ = ENNReal.ofReal (1 / 24 : ℝ) • projectiveFSMeasure := by
  let z : OnePoint ℂ := OnePoint.infty
  have hz : ({z} : Set (OnePoint ℂ)) ⊆ Set.range onePointReciprocalChart := by
    rintro _ rfl
    exact ⟨0, by simp [z, onePointReciprocalChart]⟩
  have hMass : μ {z} = 0 := by
    calc
      _ = (μ.restrict (Set.range onePointReciprocalChart)) {z} :=
        (Measure.restrict_eq_self μ hz).symm
      _ = fourthChartCurvatureOnProjectiveLine {z} := by
        rw [h₆, ← normalizedCotangentChartCurvatures_agree]
      _ = 0 := fourthChartCurvatureOnProjectiveLine_infinity
  calc
    μ = μ.restrict ({z} : Set (OnePoint ℂ))ᶜ + μ.restrict {z} :=
      (Measure.restrict_compl_add_restrict (measurableSet_singleton z)).symm
    _ = fourthChartCurvatureOnProjectiveLine := by
      rw [show ({z} : Set (OnePoint ℂ))ᶜ = Set.range (OnePoint.some : ℂ → OnePoint ℂ)
        from OnePoint.compl_infty, h₄, Measure.restrict_eq_zero.mpr hMass, add_zero]
    _ = ENNReal.ofReal (1 / 24 : ℝ) • projectiveFSMeasure :=
      fourthChartCurvatureOnProjectiveLine_eq

/-- The global curvature has mass `1/24` once both original restrictions are identified. -/
theorem originalMarkedCurvatureTotal_of_coefficient_chart_restrictions
    (μ : Measure (OnePoint ℂ))
    (h₄ : μ.restrict (Set.range (OnePoint.some : ℂ → OnePoint ℂ)) =
      fourthChartCurvatureOnProjectiveLine)
    (h₆ : μ.restrict (Set.range onePointReciprocalChart) =
      sixthChartCurvatureOnProjectiveLine) :
    (μ Set.univ).toReal = 1 / 24 := by
  rw [originalMarkedCurvatureMeasure_of_coefficient_chart_restrictions μ h₄ h₆,
    Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ENNReal.toReal_ofReal (by positivity)]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
