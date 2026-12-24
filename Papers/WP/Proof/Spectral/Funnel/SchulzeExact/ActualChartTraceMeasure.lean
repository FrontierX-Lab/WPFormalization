import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AffineChartMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralCutoffChartLp

/-! A compact Fourier chart recovers the original surface diagonal
integral using the exact Jacobian in its localized trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

set_option maxHeartbeats 500000 in
-- The original quotient and both weighted measures require unfolding their distinct carriers.
/-- The normalized Fourier chart's square density is the original
hyperbolic area on the embedded physical chart. -/
theorem actual_chart_physical_trace_integral
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (F : ActualPDE.Surface Γ → ℂ) (hF : Measurable F) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    (∫ t, (((δ^2 / (p t).im^2 : ℝ) : ℂ) * F (q (p t))) ∂squareTorusMeasure) =
      ∫ x in q '' physicalHalfOpenSquare c δ, F x ∂ActualPDE.surfaceArea Γ := by
  dsimp only
  let K := physicalHalfOpenSquare c δ
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let μ := (volume : Measure ℂ).restrict K
  let a : ℝ := (δ^2)⁻¹
  let τ := ENNReal.ofReal a
  let ρ (z : ℂ) : ℝ≥0 := Real.toNNReal (1 / z.im^2)
  let Y (z : ℂ) := (((δ^2 / z.im^2 : ℝ) : ℂ) * F (q z))
  have hK := measurableSet_physicalHalfOpenSquare c δ hδ
  have hρ : Measurable ρ := by dsimp only [ρ]; fun_prop
  have hP : MeasurePreserving p squareTorusMeasure (τ • μ) :=
    (measurePreserving_affinePhysicalSquare c δ hδ).comp measurePreserving_compactTorusSquareReadout
  have hQ : MeasurePreserving q (μ.withDensity (fun z => (ρ z : ℝ≥0∞)))
      ((ActualPDE.surfaceArea Γ).restrict (q '' K)) :=
    literal_cutoff_chart_area_measurePreserving Γ hK hUpper hInj
  have hY : Measurable Y := by
    apply Measurable.mul _ (hF.comp hQ.measurable)
    exact Complex.continuous_ofReal.measurable.comp (by fun_prop)
  have hW : ∀ᵐ z ∂μ, a • Y z = ρ z • F (q z) := by
    filter_upwards [ae_restrict_mem hK] with z hz
    have hReal : a * (δ^2 / z.im^2) = 1 / z.im^2 := by
      simp only [a,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'),one_mul]
    simp only [NNReal.smul_def,ρ,Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / z.im^2),
      Complex.real_smul,Y,← mul_assoc,← Complex.ofReal_mul,hReal]
  change (∫ t, Y (p t) ∂squareTorusMeasure) =
    ∫ x in q '' K, F x ∂ActualPDE.surfaceArea Γ
  calc
    _ = ∫ z, Y z ∂(τ • μ) := by
      have hI := integral_map (μ := squareTorusMeasure) (φ := p) (f := Y)
        hP.measurable.aemeasurable hY.aestronglyMeasurable
      rw [hP.map_eq] at hI
      exact hI.symm
    _ = ∫ z, a • Y z ∂μ := by
      rw [integral_smul_measure,integral_smul,ENNReal.toReal_ofReal (by positivity)]
    _ = ∫ z, ρ z • F (q z) ∂μ := integral_congr_ae hW
    _ = ∫ z, F (q z) ∂(μ.withDensity (fun z => (ρ z : ℝ≥0∞))) :=
      (integral_withDensity_eq_integral_smul hρ _).symm
    _ = _ := by
      rw [← hQ.map_eq]
      exact (integral_map hQ.measurable.aemeasurable hF.aestronglyMeasurable).symm

/-- The reciprocal density of the original chart adjoint cancels the
hyperbolic measure in an integral against that compact test. -/
theorem actual_physical_square_integral_of_reciprocal_density
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : InjOn (OrbitSurface.projection Γ)
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (F : ActualPDE.Surface Γ → ℂ) (hF : Measurable F) (g : ℂ → ℂ)
    (hOff : let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
      ∀ x ∉ q '' physicalHalfOpenSquare c δ, F x = 0)
    (hRead : let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
      ∀ z ∈ physicalHalfOpenSquare c δ,
        F (q z) = (((δ ^ 2)⁻¹ * z.im ^ 2 : ℝ) : ℂ) * g z) :
    ∫ x, F x ∂(ActualPDE.surfaceArea Γ) =
      ∫ t, g (affinePhysicalSquare c δ (compactTorusSquareReadout t)) ∂squareTorusMeasure := by
  let S := physicalHalfOpenSquare c δ
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let area := ActualPDE.surfaceArea Γ
  have hS := measurableSet_physicalHalfOpenSquare c δ hδ
  have hCont : ContinuousOn q S := by
    intro z hz
    exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ∞ω))
        (hUpper hz)).continuousAt).continuousWithinAt
  have hInjQ : InjOn q S := by
    intro x hx y hy he
    have hX := UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper hx)
    have hY := UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper hy)
    have hxy := hInj (show UpperHalfPlane.ofComplex x ∈ UpperHalfPlane.coe ⁻¹' S by
      rw [hX]
      exact hx) (show UpperHalfPlane.ofComplex y ∈ UpperHalfPlane.coe ⁻¹' S by
      rw [hY]
      exact hy) he
    simpa only [hX,hY] using congrArg UpperHalfPlane.coe hxy
  have hImage : MeasurableSet (q '' S) := hS.image_of_continuousOn_injOn hCont hInjQ
  have hP : Measure.QuasiMeasurePreserving p squareTorusMeasure (volume.restrict S) :=
    ((measurePreserving_affinePhysicalSquare c δ hδ).quasiMeasurePreserving.mono_right
      Measure.smul_absolutelyContinuous).comp
      measurePreserving_compactTorusSquareReadout.quasiMeasurePreserving
  change ∫ x, F x ∂area = ∫ t, g (p t) ∂squareTorusMeasure
  calc
    _ = ∫ x in q '' S, F x ∂area := by
      rw [← integral_indicator hImage]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      by_cases hx : x ∈ q '' S
      · exact (indicator_of_mem hx F).symm
      · rw [indicator_of_notMem hx,hOff x hx]
    _ = ∫ t, (((δ ^ 2 / (p t).im ^ 2 : ℝ) : ℂ) * F (q (p t))) ∂squareTorusMeasure :=
      (actual_chart_physical_trace_integral Γ c δ hδ hUpper hInj F hF).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hP.ae (ae_restrict_mem hS)] with t ht
      rw [hRead (p t) ht,← mul_assoc,← Complex.ofReal_mul]
      have hY : (p t).im ≠ 0 := (hUpper ht).ne'
      have hFactor : δ ^ 2 / (p t).im ^ 2 * ((δ ^ 2)⁻¹ * (p t).im ^ 2) = 1 := by
        field_simp [hδ.ne',hY]
      rw [hFactor,Complex.ofReal_one,one_mul]

end WP.V5.Spectral.SchulzeExact
