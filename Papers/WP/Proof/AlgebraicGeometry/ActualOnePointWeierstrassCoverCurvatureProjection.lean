import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCoarseCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentChern
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassNormalizedCoverDegree

/-! The normalized short-cubic cover projects the original marked curvature with
the multiplicity of its scheme fibre, including over the two special orbits. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry MeasureTheory WP.AlgebraicGeometry
open WP.Geometry.FubiniStudy
open scoped ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- The Chern connection on the original marked line in the finite power chart. -/
theorem fourthPowerCoverCotangentConnection (z : ℂ) (v : Fin 1 → ℂ) :
    cotangentPowerConnection 12 z v =
      logarithmicConnection (fun w => weierstrassCotangentFrameWeight 1 (w ^ 6)) z (v 0) := by
  have h : normalizedCotangentPowerFrameMetric 12 =
      (fun w => weierstrassCotangentFrameWeight 1 (w ^ 6)) := by
    funext w
    rw [weierstrassCotangentFrameWeight_fourthChart]
    unfold normalizedCotangentPowerFrameMetric
    rw [← pow_mul]
  rw [cotangentPowerConnection_apply, h]

/-- The Chern connection on the original marked line in the reciprocal power chart. -/
theorem sixthPowerCoverCotangentConnection (z : ℂ) (v : Fin 1 → ℂ) :
    cotangentPowerConnection 12 z v =
      logarithmicConnection (fun w => weierstrassCotangentFrameWeight (w ^ 4) 1) z (v 0) := by
  have h : normalizedCotangentPowerFrameMetric 12 =
      (fun w => weierstrassCotangentFrameWeight (w ^ 4) 1) := by
    funext w
    rw [weierstrassCotangentFrameWeight_sixthChart]
    unfold normalizedCotangentPowerFrameMetric
    rw [← pow_mul]
  rw [cotangentPowerConnection_apply, h]

private theorem normalizedCoverPowerPushforward :
    (normalizedCotangentChartMeasure 12).map (fun z : ℂ => z ^ 12) = planarFSMeasure := by
  rw [normalizedCotangentChartMeasure_pushforward (by decide : 0 < 12)]
  have h : ENNReal.ofReal (((12 : ℕ) : ℝ) / 12) = 1 := by norm_num
  rw [h, one_smul]

private theorem originalCurvatureMeasure_scale :
    (24 : ℝ≥0∞) • markedCoefficientCurvatureMeasure = projectiveFSMeasure := by
  rw [markedCoefficientCurvatureMeasure_eq_fourth, fourthChartCurvatureOnProjectiveLine_eq,
    smul_smul]
  have h : (24 : ℝ≥0∞) = ENNReal.ofReal (24 : ℝ) := by norm_num
  rw [h, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 24)]
  norm_num [one_smul]

/-- Both lifts of the original normalized coefficient maps project the marked Chern
measure to the same multiple of the weighted coefficient measure. -/
theorem markedCoverCurvature_pushforward :
    ((normalizedCotangentChartMeasure 12).map (fun z : ℂ => markedShortCoarseReadout 1 (z ^ 6)) =
      (24 : ℝ≥0∞) • markedCoefficientCurvatureMeasure) ∧
    ((normalizedCotangentChartMeasure 12).map (fun z : ℂ => markedShortCoarseReadout (z ^ 4) 1) =
      (24 : ℝ≥0∞) • markedCoefficientCurvatureMeasure) := by
  have hp : Measurable (fun z : ℂ => z ^ 12) := measurable_id.pow_const 12
  refine ⟨?_, ?_⟩
  · simp only [markedShortCoarseReadout_fourthChart, ← pow_mul]
    change Measure.map ((OnePoint.some : ℂ → OnePoint ℂ) ∘ fun z : ℂ => z ^ 12)
      (normalizedCotangentChartMeasure 12) = _
    rw [← Measure.map_map onePoint_some_measurable hp, normalizedCoverPowerPushforward,
      originalCurvatureMeasure_scale, projectiveFSMeasure]
  · simp only [sixthNormalizedCoarseReadout, ← pow_mul]
    change Measure.map (onePointReciprocalChart ∘ fun z : ℂ => z ^ 12)
      (normalizedCotangentChartMeasure 12) = _
    rw [← Measure.map_map measurable_onePointReciprocalChart hp, normalizedCoverPowerPushforward,
      originalCurvatureMeasure_scale, planarFSMeasure_map_onePointReciprocalChart]

/-- The multiplicity in the actual curvature projection is the intrinsic degree of
the original normalization scheme fibre, with its nonreduced multiplicities. -/
theorem markedCoverCurvature_pushforward_schemeDegree (a b : ℂ) :
    letI : Module.Finite ℂ (ActualWeierstrassPowerCover a b) :=
      Module.Finite.of_basis (actualWeierstrassPowerCover_basis a b)
    let p := actualAffineFieldMap ℂ (ActualWeierstrassPowerCover a b)
    let d := actualProperCycleDegree p (actualFiniteSchemeFundamentalCycle p)
    ((normalizedCotangentChartMeasure 12).map (fun z : ℂ => markedShortCoarseReadout 1 (z ^ 6)) =
      (d.toNat : ℝ≥0∞) • markedCoefficientCurvatureMeasure) ∧
    ((normalizedCotangentChartMeasure 12).map (fun z : ℂ => markedShortCoarseReadout (z ^ 4) 1) =
      (d.toNat : ℝ≥0∞) • markedCoefficientCurvatureMeasure) := by
  dsimp only
  rw [actualWeierstrassPowerCover_fundamentalCycle_degree]
  exact markedCoverCurvature_pushforward

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
