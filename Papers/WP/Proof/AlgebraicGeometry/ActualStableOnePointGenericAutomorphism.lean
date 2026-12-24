import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointComplexCoarseCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedAutomorphismComparison
import Papers.WP.Proof.Geometry.FubiniStudyMeasureInversion

/-! The exceptional automorphism classes have zero measure in the actual complex moduli. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory MeasureTheory Set WP.Geometry.FubiniStudy
open scoped ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

private def exceptionalCoarseCoordinates : Set (OnePoint ℂ) :=
  {OnePoint.infty} ∪ {OnePoint.some (0 : ℂ)}

private theorem exceptionalCoarseCoordinates_null :
    markedCoefficientCurvatureMeasure exceptionalCoarseCoordinates = 0 := by
  rw [markedCoefficientCurvatureMeasure_eq_fourth]
  apply measure_union_null fourthChartCurvatureOnProjectiveLine_infinity
  rw [fourthChartCurvatureOnProjectiveLine_eq, Measure.smul_apply, smul_eq_mul,
    projectiveFSMeasure_finite_singleton, mul_zero]

private theorem ae_complexStableOnePoint_unexceptional :
    ∀ᵐ c ∂complexStableOnePointCurvatureMeasure,
      complexStableOnePointCoarseHomeomorph c ∉ exceptionalCoarseCoordinates := by
  have hMeas : MeasurableSet exceptionalCoarseCoordinates :=
    (measurableSet_singleton _).union (measurableSet_singleton _)
  rw [ae_iff]
  simp only [not_not]
  change complexStableOnePointCurvatureMeasure
    (complexStableOnePointCoarseHomeomorph ⁻¹' exceptionalCoarseCoordinates) = 0
  rw [← Measure.map_apply complexStableOnePointCoarseHomeomorph.continuous.measurable hMeas,
    complexStableOnePointCurvatureMeasure_map_coarse]
  exact exceptionalCoarseCoordinates_null

/-- With respect to the original geometric curvature measure, a representative of almost
every original marked isomorphism class has precisely two marked automorphisms. -/
theorem ae_complexStableOnePoint_automorphismCard :
    ∀ᵐ c ∂complexStableOnePointCurvatureMeasure,
      ∀ F : ComplexStableOnePointFamily,
        Quotient.mk (isIsomorphicSetoid ComplexStableOnePointFamily) F = c →
          Nat.card (F ⟶ F) = 2 := by
  apply ae_complexStableOnePoint_unexceptional.mono
  intro c hc F hF
  obtain ⟨p, hp⟩ := complexStableOnePointClassOfCoefficients_surjective c
  have hCoordinate : complexStableOnePointCoarseHomeomorph c =
      markedShortCoarseReadout p.val.1 p.val.2 := by
    rw [← hp]
    exact complexStableOnePointCoarseCoordinate_ofCoefficients p
  have hA : p.val.1 ≠ 0 := by
    intro h
    apply hc
    change complexStableOnePointCoarseHomeomorph c ∈
      ({OnePoint.infty} ∪ {OnePoint.some (0 : ℂ)} : Set (OnePoint ℂ))
    exact Or.inl (by simp [hCoordinate, markedShortCoarseReadout, h])
  have hB : p.val.2 ≠ 0 := by
    intro h
    apply hc
    change complexStableOnePointCoarseHomeomorph c ∈
      ({OnePoint.infty} ∪ {OnePoint.some (0 : ℂ)} : Set (OnePoint ℂ))
    exact Or.inr (by simp [hCoordinate, markedShortCoarseReadout, hA, h])
  let G := complexStableOnePointOfCoefficients p
  have hEq : Quotient.mk (isIsomorphicSetoid ComplexStableOnePointFamily) F =
      Quotient.mk (isIsomorphicSetoid ComplexStableOnePointFamily) G :=
    hF.trans hp.symm
  obtain ⟨e⟩ : Nonempty (F ≅ G) := Quotient.exact hEq
  let changeRepresentative : (F ⟶ F) ≃ (G ⟶ G) :=
    { toFun := fun f => e.inv ≫ f ≫ e.hom
      invFun := fun g => e.hom ≫ g ≫ e.inv
      left_inv := fun f => by simp
      right_inv := fun g => by simp }
  rw [Nat.card_congr changeRepresentative]
  exact complexMarkedCubicAutomorphisms_card hA hB


/-- The ordinary curvature measure from the same real marked form on the projective coarse line. -/
def complexStableOnePointOrdinaryCurvatureMeasure : Measure ComplexStableOnePointClass :=
  (ENNReal.ofReal (1 / 12 : ℝ) • projectiveFSMeasure).map
    complexStableOnePointCoarseHomeomorph.symm

theorem complexStableOnePointOrdinaryCurvatureMeasure_eq :
    complexStableOnePointOrdinaryCurvatureMeasure =
      (2 : ℝ≥0∞) • complexStableOnePointCurvatureMeasure := by
  have h : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 24 : ℝ) = ENNReal.ofReal (1 / 12 : ℝ) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [complexStableOnePointOrdinaryCurvatureMeasure, complexStableOnePointCurvatureMeasure,
    markedCoefficientCurvatureMeasure_eq_fourth, fourthChartCurvatureOnProjectiveLine_eq,
    ← Measure.map_smul _
      complexStableOnePointCoarseHomeomorph.symm.continuous.measurable.aemeasurable,
    smul_smul, h]

/-- Integrating with the actual order of each representative recovers the original geometric
curvature measure's mass for every choice of representatives of the coarse classes. -/
theorem complexStableOnePoint_integral_inverseAutomorphismCard
    (F : ComplexStableOnePointClass → ComplexStableOnePointFamily)
    (hF : ∀ c, Quotient.mk (isIsomorphicSetoid ComplexStableOnePointFamily) (F c) = c) :
    (∫⁻ c, (Nat.card (F c ⟶ F c) : ℝ≥0∞)⁻¹ ∂complexStableOnePointOrdinaryCurvatureMeasure) =
      complexStableOnePointCurvatureMeasure univ := by
  have h : (fun c => (Nat.card (F c ⟶ F c) : ℝ≥0∞)⁻¹) =ᵐ[complexStableOnePointCurvatureMeasure]
      fun _ => (2 : ℝ≥0∞)⁻¹ := by
    apply ae_complexStableOnePoint_automorphismCard.mono
    intro c hc
    simp only [hc (F c) (hF c), Nat.cast_ofNat]
  rw [complexStableOnePointOrdinaryCurvatureMeasure_eq, lintegral_smul_measure,
    lintegral_congr_ae h, lintegral_const, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp), one_mul]

end WP.AlgebraicGeometry.MarkedCurves
