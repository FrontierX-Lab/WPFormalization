import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.SmoothGraphEnergy
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralCutoffChartLp
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompactChartLaplacianProduct

/-! The original quotient Green pairing bounds the flat first derivatives
on any fixed injective compact chart. No constant depends on its waist. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace Complex
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicModel

/-- Through the actual chart density, the hyperbolic area factor cancels
the metric coefficient of the first derivatives. The resulting flat
Dirichlet energy is bounded by the true operator graph pairing. -/
theorem literal_cutoff_chart_flat_gradient_energy (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {K : Set ℂ} (hK : MeasurableSet K)
    (hUpper : ∀ z ∈ K, 0 < z.im)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' K))
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      v (OrbitSurface.projection Γ z)) :
    let f := ActualPDE.zeroExtendedLift Γ u
    let d := fun z => ‖chartDirectionalDerivative 1 f z‖ ^ 2 + ‖chartDirectionalDerivative I f z‖ ^ 2
    Integrable d (volume.restrict K) ∧ (∫ z in K, d z) ≤ ‖hu.2.toLp u‖ * ‖hv.toLp v‖ := by
  let f := ActualPDE.zeroExtendedLift Γ u
  let d := fun z => ‖chartDirectionalDerivative 1 f z‖ ^ 2 + ‖chartDirectionalDerivative I f z‖ ^ 2
  let hC : ContDiffOn ℝ 1 f UpperHalfPlane.upperHalfPlaneSet := hu.1.of_le (by simp)
  let e := complexSurfaceGradientDensity Γ u hC
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let μ : Measure ℂ := volume.restrict K
  let ρ (z : ℂ) : ℝ≥0 := Real.toNNReal (1 / z.im ^ 2)
  let ν := μ.withDensity (fun z => (ρ z : ℝ≥0∞))
  let η := (ActualPDE.surfaceArea Γ).restrict (q '' K)
  have hρ : Measurable ρ := by dsimp only [ρ]; fun_prop
  have hP : MeasurePreserving q ν η :=
    literal_cutoff_chart_area_measurePreserving Γ hK hUpper hInj
  have hE := actual_smooth_graph_gradient_energy_le Γ u v hu hv hΔ
  change Integrable e (ActualPDE.surfaceArea Γ) ∧
    (∫ z, e z ∂ActualPDE.surfaceArea Γ) ≤ (inner ℂ (hu.2.toLp u) (hv.toLp v)).re at hE
  have hE₀ (x : ActualPDE.Surface Γ) : 0 ≤ e x := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
    change 0 ≤ complexSurfaceGradientDensity Γ u hC (OrbitSurface.projection Γ z)
    rw [complexSurfaceGradientDensity_projection]
    positivity
  have hLocal : Integrable e η := hE.1.mono_measure Measure.restrict_le_self
  have hLift : Integrable (e ∘ q) ν := hP.integrable_comp_of_integrable hLocal
  have hWeight : Integrable (fun z => ρ z • e (q z)) μ :=
    (integrable_withDensity_iff_integrable_smul hρ).mp hLift
  have hPoint : (fun z => ρ z • e (q z)) =ᵐ[μ] d := by
    filter_upwards [ae_restrict_mem hK] with z hz
    let w : ℍ := ⟨z,hUpper z hz⟩
    have hq : q z = OrbitSurface.projection Γ w := by
      exact congrArg (OrbitSurface.projection Γ) (UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper z hz))
    change ρ z • complexSurfaceGradientDensity Γ u hC (q z) = d z
    rw [hq,complexSurfaceGradientDensity_projection]
    change ρ z • (z.im ^ 2 * d z) = d z
    rw [NNReal.smul_def,smul_eq_mul]
    dsimp only [ρ]
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / z.im ^ 2)]
    field_simp [(hUpper z hz).ne']
  refine ⟨hWeight.congr hPoint,?_⟩
  calc
    _ = ∫ z, ρ z • e (q z) ∂μ := integral_congr_ae hPoint.symm
    _ = ∫ z, e (q z) ∂ν := (integral_withDensity_eq_integral_smul hρ _).symm
    _ = ∫ z, e z ∂η := by
      rw [← hP.map_eq]
      exact (integral_map hP.measurable.aemeasurable (hP.map_eq.symm ▸ hLocal.aestronglyMeasurable)).symm
    _ ≤ ∫ z, e z ∂ActualPDE.surfaceArea Γ :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hE₀) hE.1
    _ ≤ _ := hE.2.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))

end WP.V5.Spectral.SchulzeExact
