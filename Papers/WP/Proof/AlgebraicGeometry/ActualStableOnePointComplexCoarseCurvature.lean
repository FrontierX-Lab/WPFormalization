import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointComplexCoarseSpace
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCoverCurvatureProjection

/-! The marked Chern measure on the coarse classes of the original complex stable curves. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry MeasureTheory Set WP.AlgebraicGeometry
open WP.Geometry.FubiniStudy
open scoped ENNReal WP.Geometry.FubiniStudy

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

instance : MeasurableSpace ComplexStableOnePointClass := borel _
instance : BorelSpace ComplexStableOnePointClass := ⟨rfl⟩

private def normalizedPowerCoefficients (b : Bool) (z : ℂ) : NonzeroMarkedShortCoefficients :=
  match b with
  | false => ⟨(1, z ^ 6), Or.inl one_ne_zero⟩
  | true => ⟨(z ^ 4, 1), Or.inr one_ne_zero⟩

/-- The two power charts considered as maps to the original marked isomorphism classes. -/
def complexStableOnePointPowerChart (b : Bool) (z : ℂ) : ComplexStableOnePointClass :=
  complexStableOnePointClassOfCoefficients (normalizedPowerCoefficients b z)

theorem continuous_complexStableOnePointPowerChart (b : Bool) :
    Continuous (complexStableOnePointPowerChart b) := by
  apply (continuous_coinduced_rng : Continuous complexStableOnePointClassOfCoefficients).comp
  cases b
  · exact (continuous_const.prodMk (continuous_id.pow 6)).subtype_mk _
  · exact ((continuous_id.pow 4).prodMk continuous_const).subtype_mk _

/-- The actual marked Chern measure descended in the original complex charts. -/
def complexStableOnePointCurvatureMeasure : Measure ComplexStableOnePointClass :=
  markedCoefficientCurvatureMeasure.map complexStableOnePointCoarseHomeomorph.symm

theorem complexStableOnePointCurvatureMeasure_map_coarse :
    complexStableOnePointCurvatureMeasure.map complexStableOnePointCoarseHomeomorph =
      markedCoefficientCurvatureMeasure := by
  rw [complexStableOnePointCurvatureMeasure, Measure.map_map
    complexStableOnePointCoarseHomeomorph.continuous.measurable
    complexStableOnePointCoarseHomeomorph.symm.continuous.measurable]
  have h : complexStableOnePointCoarseHomeomorph ∘
      complexStableOnePointCoarseHomeomorph.symm = id :=
    funext complexStableOnePointCoarseHomeomorph.apply_symm_apply
  rw [h, Measure.map_id]

private theorem complexStableOnePointPowerChart_pushforward (b : Bool) :
    (normalizedCotangentChartMeasure 12).map (complexStableOnePointPowerChart b) =
      (24 : ℝ≥0∞) • complexStableOnePointCurvatureMeasure := by
  let H := complexStableOnePointCoarseHomeomorph
  apply H.measurableEmbedding.map_injective
  rw [Measure.map_smul _ H.continuous.measurable.aemeasurable,
    complexStableOnePointCurvatureMeasure_map_coarse,
    Measure.map_map H.continuous.measurable
      (continuous_complexStableOnePointPowerChart b).measurable]
  have h : H ∘ complexStableOnePointPowerChart b =
      markedShortCoefficientReadout ∘ normalizedPowerCoefficients b :=
    funext fun z => complexStableOnePointCoarseCoordinate_ofCoefficients _
  rw [h]
  cases b
  · exact markedCoverCurvature_pushforward.1
  · exact markedCoverCurvature_pushforward.2

/-- The pushforward factor on the actual coarse space is the intrinsic fibre degree. -/
theorem complexStableOnePointPowerChart_pushforward_schemeDegree (a b : ℂ) (j : Bool) :
    letI : Module.Finite ℂ (ActualWeierstrassPowerCover a b) :=
      Module.Finite.of_basis (actualWeierstrassPowerCover_basis a b)
    let p := actualAffineFieldMap ℂ (ActualWeierstrassPowerCover a b)
    let d := actualProperCycleDegree p (actualFiniteSchemeFundamentalCycle p)
    (normalizedCotangentChartMeasure 12).map (complexStableOnePointPowerChart j) =
      (d.toNat : ℝ≥0∞) • complexStableOnePointCurvatureMeasure := by
  dsimp only
  rw [actualWeierstrassPowerCover_fundamentalCycle_degree]
  exact complexStableOnePointPowerChart_pushforward j

/-- The original complex stable one-pointed coarse classes have total marked curvature 1/24. -/
theorem complexStableOnePointCurvatureMeasure_total :
    (complexStableOnePointCurvatureMeasure univ).toReal = 1 / 24 := by
  rw [complexStableOnePointCurvatureMeasure,
    Measure.map_apply complexStableOnePointCoarseHomeomorph.symm.continuous.measurable
      MeasurableSet.univ, preimage_univ]
  exact markedCoefficientCurvatureMeasure_total

end WP.AlgebraicGeometry.MarkedCurves
