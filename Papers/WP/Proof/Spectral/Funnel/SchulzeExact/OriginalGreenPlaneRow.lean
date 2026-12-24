import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPolarMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenProfileMeasurable
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenPeriodization

/-! Absolute Green row integrability and exact spatial/angle readout
for the original quotient and its literal Dirichlet representatives. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.V5.Local WP.V5.Local.Representation WP.V5.AmbientSpectral WP.V5.Task2.CriticalMoving

namespace WP.V5.Spectral.SchulzeExact

private theorem green_profile_measurable_distance (s : ℝ) (hs : 1 < s) (z : ℍ) :
    Measurable (fun y : ℍ => freeHyperbolicGreenProfile (s : ℂ) (dist z y)) :=
  (free_hyperbolic_green_profile_measurable s hs).comp
    (continuous_const.dist continuous_id).measurable

private theorem radial_positive_ae :
    ∀ᵐ r ∂actualPolarGlobalRadialMeasure, 0 < r := by
  have h : actualPolarGlobalRadialMeasure ≪ volume.restrict (Ioi (0 : ℝ)) :=
    withDensity_absolutelyContinuous ..
  exact h.ae_le (ae_restrict_mem measurableSet_Ioi)

private theorem green_radial_absolute_integrable (s : ℝ) (hs : 1 < s) :
    Integrable (freeHyperbolicGreenProfile (s : ℂ)) actualPolarGlobalRadialMeasure := by
  let D (r : ℝ) := (actualPolarDensity r).toNNReal
  have hD : Measurable D :=
    (continuous_real_toNNReal.comp (continuous_const.mul Real.continuous_sinh)).measurable
  change Integrable (freeHyperbolicGreenProfile (s : ℂ))
    ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => (D r : ℝ≥0∞)))
  apply (integrable_withDensity_iff_integrable_smul hD).mpr
  apply ((free_hyperbolic_green_density_integrable s hs).const_mul ((2 * Real.pi : ℝ) : ℂ)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hR : 0 ≤ actualPolarDensity r := mul_nonneg
    (by positivity) (Real.sinh_nonneg_iff.mpr (mem_Ioi.mp hr).le)
  rw [NNReal.smul_def,Complex.real_smul,show (D r : ℝ) = actualPolarDensity r from Real.coe_toNNReal _ hR]
  unfold actualPolarDensity
  push_cast
  ring

private theorem dist_actual_centered_polar (z : ℍ) (r θ : ℝ) :
    dist z (modelFrame (z, θ) • axis r) = |r| := by
  let g := modelFrame (z,θ)
  have hA : axis 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  have hRoot : g • axis 0 = z := by rw [hA]; exact modelFrame_smul_I _
  change dist z (g • axis r) = _
  rw [← hRoot,(isometry_smul ℍ g).dist_eq, isometry_axis.dist_eq]
  simp [Real.dist_eq,abs_neg]

/-- Each literal Green row is absolutely integrable on the full
original upper half-plane against every bounded measurable source. -/
theorem actual_green_plane_row_integrable (s : ℝ) (hs : 1 < s) (z : ℍ)
    (u : ℍ → ℂ) (hu : Measurable u) (M : ℝ) (hM : ∀ y, ‖u y‖ ≤ M) :
    Integrable (fun y : ℍ => freeHyperbolicGreenProfile (s : ℂ) (dist z y) * u y) := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  let P (p : ℝ × ℝ) := modelFrame (z,p.2) • axis p.1
  let G := freeHyperbolicGreenProfile (s : ℂ)
  let F (y : ℍ) := G (dist z y) * u y
  let polarMeasure := actualPolarGlobalRadialMeasure.prod rotationAngleLaw
  have hMP : MeasurePreserving P polarMeasure volume := ⟨by
    exact ((continuous_modelFrame.comp (continuous_const.prodMk continuous_snd)).smul
      (isometry_axis.continuous.comp continuous_fst)).measurable, actual_polar_plane_measure z⟩
  have hF : Measurable F := (green_profile_measurable_distance s hs z).mul hu
  apply (hMP.integrable_comp hF.aestronglyMeasurable).mp
  apply ((green_radial_absolute_integrable s hs).norm.mul_prod (integrable_const M)).mono'
    (hF.comp hMP.measurable).aestronglyMeasurable
  have hR : ∀ᵐ p ∂polarMeasure, 0 < p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := actualPolarGlobalRadialMeasure) (ν := rotationAngleLaw)).ae
      radial_positive_ae
  filter_upwards [hR] with p hp
  obtain ⟨r,θ⟩ := p
  change ‖G (dist z (modelFrame (z, θ) • axis r)) * u (P (r,θ))‖ ≤ ‖G r‖ * M
  rw [norm_mul,dist_actual_centered_polar,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local notation "Q" => ActualPDE.Surface l.group
local notation "π" => OrbitSurface.projection l.group
local notation "A" => originalNativeAngularMean Γ l

/-- The Dirichlet-periodized Green row is the same original angular
Green integral. Both integrations use the native physical measures. -/
theorem original_green_dirichlet_eq_angular [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (s : ℝ) (hs : 1 < s) (u : Q → ℂ) (hu : Continuous u) (M : ℝ)
    (hM : ∀ q, ‖u q‖ ≤ M) (z : ℍ) :
    (∫ y in dirichletCell l.group UpperHalfPlane.I,
      orbitHyperbolicGreenKernel l.group (s : ℂ) (π z) (π y) * u (π y)) =
      ∫ r in Ioi (0 : ℝ),
        (((actualPolarDensity r : ℝ) : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r) *
          A r u (π z) := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  let P (p : ℝ × ℝ) := modelFrame (z,p.2) • axis p.1
  let F (y : ℍ) := freeHyperbolicGreenProfile (s : ℂ) (dist z y) * u (π y)
  let polarMeasure := actualPolarGlobalRadialMeasure.prod rotationAngleLaw
  let D (r : ℝ) := (actualPolarDensity r).toNNReal
  have hU : Measurable (fun y => u (π y)) := (hu.comp (OrbitSurface.continuous_projection l.group)).measurable
  have hF : Measurable F := (green_profile_measurable_distance s hs z).mul hU
  have hI : Integrable F := actual_green_plane_row_integrable s hs z _ hU M (fun y => hM (π y))
  have hMP : MeasurePreserving P polarMeasure volume := ⟨by
    exact ((continuous_modelFrame.comp (continuous_const.prodMk continuous_snd)).smul
      (isometry_axis.continuous.comp continuous_fst)).measurable, actual_polar_plane_measure z⟩
  have hFP : Integrable (fun p : ℝ × ℝ => F (P p))
      (actualPolarGlobalRadialMeasure.prod rotationAngleLaw) :=
    hMP.integrable_comp_of_integrable hI
  have hD : Measurable D :=
    (continuous_real_toNNReal.comp (continuous_const.mul Real.continuous_sinh)).measurable
  rw [actual_dirichlet_integral_green_row l.group (s : ℂ) z u hF hI]
  change (∫ y : ℍ, F y) = _
  rw [← hMP.map_eq,integral_map hMP.measurable.aemeasurable hF.aestronglyMeasurable]
  rw [integral_prod (fun p : ℝ × ℝ => F (P p)) hFP]
  calc
    _ = ∫ r, freeHyperbolicGreenProfile (s : ℂ) r * A r u (π z) ∂actualPolarGlobalRadialMeasure := by
      apply integral_congr_ae
      filter_upwards [radial_positive_ae] with r hr
      have hP (θ : ℝ) : F (P (r, θ)) = freeHyperbolicGreenProfile (s : ℂ) r *
          u (π (modelFrame (z, θ) • axis r)) := by
        unfold F P
        rw [dist_actual_centered_polar,abs_of_pos hr]
      simp_rw [hP]
      rw [integral_const_mul,originalNativeAngularMean_projection]
    _ = ∫ r in Ioi (0 : ℝ), D r • (freeHyperbolicGreenProfile (s : ℂ) r * A r u (π z)) :=
      integral_withDensity_eq_integral_smul hD _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hR : 0 ≤ actualPolarDensity r := mul_nonneg
        (by positivity) (Real.sinh_nonneg_iff.mpr (mem_Ioi.mp hr).le)
      rw [NNReal.smul_def,Complex.real_smul,
        show (D r : ℝ) = actualPolarDensity r from Real.coe_toNNReal _ hR]
      ring

end WP.V5.Spectral.SchulzeExact
