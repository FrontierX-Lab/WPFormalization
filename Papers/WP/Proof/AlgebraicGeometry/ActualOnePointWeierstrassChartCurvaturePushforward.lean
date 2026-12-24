import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentDensity
import Papers.WP.Proof.Geometry.ComplexPolarPowerIntegral
import Papers.WP.Proof.Geometry.FubiniStudyMeasureInversion

/-! Local pushforward of the marked conormal curvature in the genuine
normalized one-point Weierstrass charts. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set WP.Geometry.ComplexPolarPower WP.Geometry.FubiniStudy
open scoped ENNReal WP.Geometry.FubiniStudy

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

private theorem density_nonnegative (m : ℕ) (z : ℂ) :
    0 ≤ normalizedCotangentPowerDensity m z := by
  rw [normalizedCotangentPowerDensity_apply]
  positivity

private theorem density_integrable {m : ℕ} (hm : 0 < m) :
    Integrable (normalizedCotangentPowerDensity m) := by
  by_contra h
  have hv := integral_normalizedCotangentPowerDensity m hm
  rw [integral_undef h] at hv
  have hmp : 0 < (m : ℝ) / 12 := by positivity
  linarith

private theorem jacobian_mul_fsDensity (m : ℕ) (z : ℂ) :
    powerJacobian m z * fsDensity (z ^ m) = 12 * normalizedCotangentPowerDensity m z := by
  simp only [powerJacobian, fsDensity, normalizedCotangentPowerDensity_apply, norm_pow,
    ← pow_mul, Nat.mul_comm m 2, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem fsDensity_le (z : ℂ) : fsDensity z ≤ 1 / Real.pi := by
  have h : Real.pi ≤ Real.pi * (1 + ‖z‖ ^ 2) ^ 2 := by
    calc
      Real.pi = Real.pi * 1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖ ^ 2)]) Real.pi_pos.le
  exact div_le_div_of_nonneg_left zero_le_one Real.pi_pos h

private theorem boundedAngularIntegral {g : ℂ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) (r a b : ℝ) :
    IntervalIntegrable (fun θ => g (Complex.polarCoord.symm (r, θ))) volume a b := by
  have hc : Continuous (fun θ : ℝ => Complex.polarCoord.symm (r, θ)) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  exact (intervalIntegrable_const (c := M) (μ := volume) (a := a) (b := b)).mono_fun'
    (hg.comp hc.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => hM _)

/-- The (m)-th normalized curvature chart pushes the restricted integral
of the original marked line to (m/12) times the same Fubini–Study
integral. Taking (m=2) or (m=3) gives the respective two charts. -/
theorem normalizedCotangentPowerDensity_setIntegral_preimage {m : ℕ} (hm : 0 < m)
    {s : Set ℂ} (hs : MeasurableSet s) :
    (∫ z in (fun z : ℂ => z ^ m) ⁻¹' s, normalizedCotangentPowerDensity m z) =
      ((m : ℝ) / 12) * ∫ z in s, fsDensity z := by
  let g := s.indicator fsDensity
  have hg : Measurable g := fsDensity_continuous.measurable.indicator hs
  have hgInt : Integrable g := fsDensity_integrable.indicator hs
  have hgBound (z : ℂ) : ‖g z‖ ≤ 1 / Real.pi := by
    by_cases hz : z ∈ s
    · simpa [g, hz, Real.norm_of_nonneg (fsDensity_pos z).le] using fsDensity_le z
    · simp [g, hz, Real.pi_pos.le]
  have hp : Measurable (fun z : ℂ => z ^ m) := measurable_id.pow_const m
  let sPower := (fun z : ℂ => z ^ m) ⁻¹' s
  have hRewrite : (fun z => powerJacobian m z * g (z ^ m)) =
      sPower.indicator (fun z => 12 * normalizedCotangentPowerDensity m z) := by
    funext z
    by_cases hz : z ^ m ∈ s
    · simpa [g, sPower, hz] using jacobian_mul_fsDensity m z
    · simp [g, sPower, hz]
  have hPower : Integrable (fun z => powerJacobian m z * g (z ^ m)) := by
    rw [hRewrite]
    exact ((density_integrable hm).const_mul 12).indicator (hp hs)
  have h := integral_powerJacobian hm g hg hgInt hPower (boundedAngularIntegral hg hgBound)
  rw [hRewrite, integral_indicator (hp hs), integral_const_mul,
    show g = s.indicator fsDensity from rfl, integral_indicator hs] at h
  linarith

/-- The positive measure furnished by the original normalized chart curvature. -/
def normalizedCotangentChartMeasure (m : ℕ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (normalizedCotangentPowerDensity m z))

theorem normalizedCotangentChartMeasure_pushforward {m : ℕ} (hm : 0 < m) :
    (normalizedCotangentChartMeasure m).map (fun z : ℂ => z ^ m) =
      ENNReal.ofReal ((m : ℝ) / 12) • planarFSMeasure := by
  ext s hs
  have hp : Measurable (fun z : ℂ => z ^ m) := measurable_id.pow_const m
  have ha := hp hs
  have hDensity (μ : Measure ℂ) :
      0 ≤ᵐ[μ] normalizedCotangentPowerDensity m :=
    Filter.Eventually.of_forall (density_nonnegative m)
  have hFS (μ : Measure ℂ) : 0 ≤ᵐ[μ] fsDensity :=
    Filter.Eventually.of_forall fun z => (fsDensity_pos z).le
  have h₁ : IntegrableOn (normalizedCotangentPowerDensity m) ((fun z : ℂ => z ^ m) ⁻¹' s) :=
    (density_integrable hm).integrableOn
  have h₂ : IntegrableOn fsDensity s := fsDensity_integrable.integrableOn
  rw [Measure.map_apply hp hs, normalizedCotangentChartMeasure, withDensity_apply _ ha,
    Measure.smul_apply, smul_eq_mul, planarFSMeasure, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal h₁ (hDensity _),
    ← ofReal_integral_eq_lintegral_ofReal h₂ (hFS _),
    normalizedCotangentPowerDensity_setIntegral_preimage hm hs,
    ENNReal.ofReal_mul (by positivity)]

/-- Divide each actual normalized local chart by its full stabilizer-group
order, including the generic ineffective subgroup of order two. -/
theorem normalizedCotangentCharts_weightedPushforward :
    ((4 : ℝ≥0∞)⁻¹ • (normalizedCotangentChartMeasure 2).map (fun z : ℂ => z ^ 2) =
      ENNReal.ofReal (1 / 24 : ℝ) • planarFSMeasure) ∧
    ((6 : ℝ≥0∞)⁻¹ • (normalizedCotangentChartMeasure 3).map (fun z : ℂ => z ^ 3) =
      ENNReal.ofReal (1 / 24 : ℝ) • planarFSMeasure) := by
  rw [normalizedCotangentChartMeasure_pushforward (by decide : 0 < 2),
    normalizedCotangentChartMeasure_pushforward (by decide : 0 < 3), smul_smul, smul_smul]
  constructor
  · have h : (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((2 : ℕ) / (12 : ℝ)) =
        ENNReal.ofReal (1 / 24 : ℝ) := by
      have h₄ : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := by norm_num
      rw [← h₄, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    rw [h]
  · have h : (6 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((3 : ℕ) / (12 : ℝ)) =
        ENNReal.ofReal (1 / 24 : ℝ) := by
      have h₆ : ENNReal.ofReal (6 : ℝ) = (6 : ℝ≥0∞) := by norm_num
      rw [← h₆, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6),
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    rw [h]

/-- Curvature pushed through the actual square coarse coordinate, including
its normalization by the full order-four group. The other chart exhibits
the omitted orbit as a point. -/
def fourthChartCurvatureOnProjectiveLine : Measure (OnePoint ℂ) :=
  (4 : ℝ≥0∞)⁻¹ • (normalizedCotangentChartMeasure 2).map (fun z : ℂ => OnePoint.some (z ^ 2))

theorem fourthChartCurvatureOnProjectiveLine_eq :
    fourthChartCurvatureOnProjectiveLine =
      ENNReal.ofReal (1 / 24 : ℝ) • projectiveFSMeasure := by
  have hp : Measurable (fun z : ℂ => z ^ 2) := measurable_id.pow_const 2
  unfold fourthChartCurvatureOnProjectiveLine
  change (4 : ℝ≥0∞)⁻¹ • Measure.map
    ((OnePoint.some : ℂ → OnePoint ℂ) ∘ (fun z : ℂ => z ^ 2))
      (normalizedCotangentChartMeasure 2) = _
  rw [← Measure.map_map onePoint_some_measurable hp,
    ← Measure.map_smul _ onePoint_some_measurable.aemeasurable,
    normalizedCotangentCharts_weightedPushforward.1,
    Measure.map_smul _ onePoint_some_measurable.aemeasurable, projectiveFSMeasure]

theorem fourthChartCurvatureOnProjectiveLine_infinity :
    fourthChartCurvatureOnProjectiveLine {(OnePoint.infty : OnePoint ℂ)} = 0 := by
  rw [fourthChartCurvatureOnProjectiveLine_eq, Measure.smul_apply, smul_eq_mul,
    projectiveFSMeasure_infty, mul_zero]

theorem fourthChartCurvatureOnProjectiveLine_total :
    fourthChartCurvatureOnProjectiveLine univ = ENNReal.ofReal (1 / 24 : ℝ) := by
  rw [fourthChartCurvatureOnProjectiveLine_eq, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]

/-- The curvature of the order-six chart after its actual cubing and
reciprocal coordinate maps. Its point over infinity has zero area. -/
def sixthChartCurvatureOnProjectiveLine : Measure (OnePoint ℂ) :=
  (6 : ℝ≥0∞)⁻¹ • (normalizedCotangentChartMeasure 3).map
    (fun z : ℂ => onePointReciprocalChart (z ^ 3))

theorem sixthChartCurvatureOnProjectiveLine_eq :
    sixthChartCurvatureOnProjectiveLine =
      ENNReal.ofReal (1 / 24 : ℝ) • projectiveFSMeasure := by
  have hp : Measurable (fun z : ℂ => z ^ 3) := measurable_id.pow_const 3
  unfold sixthChartCurvatureOnProjectiveLine
  change (6 : ℝ≥0∞)⁻¹ • Measure.map (onePointReciprocalChart ∘ (fun z : ℂ => z ^ 3))
    (normalizedCotangentChartMeasure 3) = _
  rw [← Measure.map_map measurable_onePointReciprocalChart hp,
    ← Measure.map_smul _ measurable_onePointReciprocalChart.aemeasurable,
    normalizedCotangentCharts_weightedPushforward.2,
    Measure.map_smul _ measurable_onePointReciprocalChart.aemeasurable,
    planarFSMeasure_map_onePointReciprocalChart]

/-- Both actual orbifold weights give the same global curvature measure. -/
theorem normalizedCotangentChartCurvatures_agree :
    fourthChartCurvatureOnProjectiveLine = sixthChartCurvatureOnProjectiveLine := by
  rw [fourthChartCurvatureOnProjectiveLine_eq, sixthChartCurvatureOnProjectiveLine_eq]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
