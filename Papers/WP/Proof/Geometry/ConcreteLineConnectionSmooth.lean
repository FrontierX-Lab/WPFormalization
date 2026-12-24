import Papers.WP.Proof.Geometry.LineConnectionSectionSmooth

/-! The previously constructed actual Fubini--Study and conformal connections
satisfy Mathlib's complete smooth-connection class. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham FubiniStudy ConformalChern
open Bundle Set

theorem fubiniStudy_chartLinear_smooth (i : Bool) :
    ContDiff ℝ ∞ (connectionChartLinear hyperplaneCovariantDerivative i) := by
  have he : connectionChartLinear hyperplaneCovariantDerivative i =
      fun z => connectionCoeff z • ContinuousLinearMap.id ℝ ℂ := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    exact connectionChartLinear_fubiniStudy i z v
  rw [he]
  exact connectionCoeff_contDiff.smul contDiff_const

instance fubiniStudy_smooth_connection :
    CovariantDerivative.ContMDiffCovariantDerivative hyperplaneCovariantDerivative ∞ :=
  smoothConnectionOfCoefficients _ fubiniStudy_complexCompatible fubiniStudy_chartLinear_smooth

theorem conformal_difference_chartLinear (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) (z : ℂ) :
    differenceChartLinear (conformalCovariantDerivative φ hφ) hyperplaneCovariantDerivative i z =
      partialDifferential (scalarChart φ i) z := by
  rw [differenceChartLinear_actual_pullback _ _ (conformal_complexCompatible φ hφ)
    fubiniStudy_complexCompatible, scalarDifference_conformal]
  apply ContinuousLinearMap.ext
  intro v
  change partialAt φ hφ (pointPatch i z)
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z v) = _
  rw [partialAt_eq_chart φ hφ i _ (pointPatch_mem_lineChart i z), lineChart_pointPatch]
  exact congrArg (partialDifferential (scalarChart φ i) z)
    (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (chart_patch_derivative_identity i z))

theorem conformal_chartLinear_smooth (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) :
    ContDiff ℝ ∞ (connectionChartLinear (conformalCovariantDerivative φ hφ) i) := by
  have he : connectionChartLinear (conformalCovariantDerivative φ hφ) i =
      (fun z => partialDifferential (scalarChart φ i) z) +
        connectionChartLinear hyperplaneCovariantDerivative i := by
    funext z
    exact sub_eq_iff_eq_add.mp (conformal_difference_chartLinear φ hφ i z)
  rw [he]
  exact (partialDifferential_contDiff _ (scalarChart_smooth φ hφ i)).add
    (fubiniStudy_chartLinear_smooth i)

instance conformal_smooth_connection (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    CovariantDerivative.ContMDiffCovariantDerivative (conformalCovariantDerivative φ hφ) ∞ :=
  smoothConnectionOfCoefficients _ (conformal_complexCompatible φ hφ)
    (conformal_chartLinear_smooth φ hφ)

/-- The constructed general smooth difference form is exactly the old actual ∂φ. -/
theorem conformal_actual_difference (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    differenceAtlas (conformalCovariantDerivative φ hφ) hyperplaneCovariantDerivative
      (conformal_complexCompatible φ hφ) fubiniStudy_complexCompatible = projectivePartial φ hφ := by
  apply (differenceAtlas_unique _ _ (conformal_complexCompatible φ hφ)
    fubiniStudy_complexCompatible (projectivePartial φ hφ) ?_).symm
  intro s p _ v
  rw [conformalCovariantDerivative_apply,add_sub_cancel_left]
  rfl

/-- The same actual curvature representatives are the exterior derivative of
this instantiated general difference form. -/
theorem conformal_curvature_actual_difference (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    conformalCurvature φ hφ - curvatureAtlas =
      atlasDifferential 1 (differenceAtlas (conformalCovariantDerivative φ hφ)
        hyperplaneCovariantDerivative (conformal_complexCompatible φ hφ)
        fubiniStudy_complexCompatible) := by
  rw [conformal_actual_difference]
  exact conformalCurvature_difference φ hφ

end WP.Geometry.LineConnection
