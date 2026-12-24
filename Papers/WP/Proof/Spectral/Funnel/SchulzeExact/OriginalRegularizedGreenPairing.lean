import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenQuotient
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenSpatialReadout

/-! The original pairings of the signed regularized Green kernel. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane InnerProductSpace ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "π" => OrbitSurface.projection l.group
local notation "D" => dirichletCell l.group UpperHalfPlane.I
local notation "rArea" => (volume.restrict (Ioi (0 : ℝ)))

private theorem original_dirichlet_row_integrable (s : ℝ) (hs : 1 < s) (z : ℍ)
    (u : Q → ℂ) (hu : Measurable u) (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) :
    IntegrableOn (fun y => orbitHyperbolicGreenKernel l.group (s : ℂ) (π z) (π y) *
      u (π y)) D volume := by
  let F (y : ℍ) := freeHyperbolicGreenProfile (s : ℂ) (dist z y) * u (π y)
  let μ := (volume : Measure ℍ).restrict D
  have hDist : Continuous (fun y : ℍ => dist z y) := continuous_const.dist continuous_id
  have hF : Measurable F :=
    ((free_hyperbolic_green_profile_measurable s hs).comp hDist.measurable).mul
      (hu.comp (OrbitSurface.measurable_projection l.group))
  have hI : Integrable F :=
    actual_green_plane_row_integrable s hs z (u ∘ π)
      (hu.comp (OrbitSurface.measurable_projection l.group)) M (fun y => hM (π y))
  have hT (y : ℍ) :
      orbitHyperbolicGreenKernel l.group (s : ℂ) (π z) (π y) * u (π y) =
        ∑' g : l.group, F (g • y) := by
    rw [orbit_hyperbolic_green_projection,periodizedHyperbolicGreenKernel,← tsum_mul_right]
    apply tsum_congr
    intro g
    simp only [F,OrbitSurface.projection_smul]
  have hMeasTerm (g : l.group) : Measurable (fun y : ℍ => F (g • y)) :=
    hF.comp (continuous_const_smul g).measurable
  simp_rw [hT]
  refine ⟨(Measurable.tsum hMeasTerm).aestronglyMeasurable,?_⟩
  change (∫⁻ y, ‖∑' g : l.group, F (g • y)‖ₑ ∂μ) < ∞
  have hAbs : (∑' g : l.group, ∫⁻ y, ‖F (g • y)‖ₑ ∂μ) ≠ ∞ := by
    rw [← (isFundamentalDomain_dirichletCell l.group UpperHalfPlane.I).lintegral_eq_tsum''
      (fun y => ‖F y‖ₑ)]
    exact hI.2.ne
  apply lt_of_le_of_lt _ hAbs.lt_top
  rw [← lintegral_tsum (fun g => (hMeasTerm g).enorm.aemeasurable)]
  exact lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)

private theorem angular_weighted_outer_integrable {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [SigmaFinite μ] (w : ℝ → ℂ) (hw : Integrable w rArea)
    (A : ℝ × X → ℂ) (hA : Continuous A) (M : ℝ) (hM : ∀ p, ‖A p‖ ≤ M)
    (v : X → ℂ) (hv : Continuous v) (hV : Integrable v μ) :
    Integrable (fun q => inner ℂ (v q) (∫ r, w r • A (r,q) ∂rArea)) μ := by
  let F (r : ℝ) (q : X) := w r • inner ℂ (v q) (A (r,q))
  have hWm := hw.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := rArea) (ν := μ))
  have hFm : AEStronglyMeasurable (Function.uncurry F) (Measure.prod rArea μ) :=
    hWm.smul ((hv.comp continuous_snd).inner hA).aestronglyMeasurable
  have hFi : Integrable (Function.uncurry F) (Measure.prod rArea μ) := by
    apply (hw.norm.mul_prod (hV.norm.mul_const M)).mono' hFm
    exact ae_of_all _ (fun p => by
      change ‖w p.1 • inner ℂ (v p.2) (A p)‖ ≤ ‖w p.1‖ * (‖v p.2‖ * M)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM p) (norm_nonneg _)))
        (norm_nonneg _))
  apply hFi.integral_prod_right.congr
  apply ae_of_all
  intro q
  have hAq : Continuous (fun r => A (r,q)) := hA.comp (continuous_id.prodMk continuous_const)
  have hRow : Integrable (fun r => w r • A (r,q)) rArea := by
    apply (hw.norm.mul_const M).mono' (hw.aestronglyMeasurable.smul hAq.aestronglyMeasurable)
    exact ae_of_all _ (fun r => by
      change ‖w r • A (r,q)‖ ≤ ‖w r‖ * M
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM (r,q)) (norm_nonneg _))
  let ell := (innerSL ℂ (v q)).restrictScalars ℝ
  simpa only [ell,F,Function.uncurry,map_smul,ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply] using ell.integral_comp_comm hRow

private theorem original_dirichlet_outer_integrable (s : ℝ) (hs : 1 < s)
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v) (hcv : HasCompactSupport v)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) :
    Integrable (fun q => inner ℂ (v q) (∫ y in D,
      orbitHyperbolicGreenKernel l.group (s : ℂ) q (π y) * u (π y))) qArea := by
  let A := originalNativeAngularMean Γ l
  have hBound (p : ℝ × Q) : ‖A p.1 u p.2‖ ≤ M := by
    let : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
    obtain ⟨z,hz⟩ := OrbitSurface.projection_surjective l.group p.2
    rw [← hz,show A p.1 u (π z) = _ from originalNativeAngularMean_projection Γ l p.1 u z]
    simpa using norm_integral_le_of_norm_le_const (μ := rotationAngleLaw)
      (ae_of_all _ (fun θ => hM (π (modelFrame (z,θ) • Axial.axis p.1))))
  have hAngular := angular_weighted_outer_integrable qArea (freeHyperbolicGreenWeight s)
    (free_hyperbolic_green_weight_integrable s hs) (fun p => A p.1 u p.2)
    (originalNativeAngularMean_continuous_joint Γ l u hu M hM) M hBound v hv
    (hv.integrable_of_hasCompactSupport hcv)
  apply hAngular.congr
  apply ae_of_all
  intro q
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group q
  have hRow := (original_green_dirichlet_eq_angular Γ l s hs u hu M hM z).symm
  simpa only [actualPolarDensity,freeHyperbolicGreenWeight,smul_eq_mul] using
    congrArg (fun x : ℂ => inner ℂ (v (π z)) x) hRow

omit [IsCancelSMul l.group ℍ] in
private theorem actual_projection_fibre_null (q : Q) :
    ∀ᵐ y ∂((volume : Measure ℍ).restrict D), q ≠ π y := by
  have hz (x : ℍ) : (volume : Measure ℍ) {x} = 0 := by
    rw [UpperHalfPlane.volume_eq_lintegral,image_singleton]
    simp
  let : NullSingletonClass (volume : Measure ℍ) := ⟨hz⟩
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective l.group q
  have hSub : {y : ℍ | ¬π x ≠ π y} ⊆ range (fun g : l.group => g • x) := by
    intro y hy
    exact (OrbitSurface.projection_eq_iff l.group x y).mp (not_ne_iff.mp hy)
  have hZero : (volume : Measure ℍ) (range (fun g : l.group => g • x)) = 0 :=
    (countable_range _).measure_zero _
  have hRest : ((volume : Measure ℍ).restrict D) (range (fun g : l.group => g • x)) ≤
      (volume : Measure ℍ) (range (fun g : l.group => g • x)) :=
    Measure.restrict_le_self (s := D) _
  rw [hZero] at hRest
  exact ae_iff.mpr (measure_mono_null hSub (le_antisymm hRest bot_le))

/-- Compact tests pair the true original resolvent difference against its
continuous regularized Dirichlet kernel on the complete native surface,
with compact support for the test functions. -/
theorem actual_regularized_green_inner_dirichlet (s w : ℝ) (hs : 1 < s) (hw : 1 < w)
    (c : ℂ) (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hU : MemLp u 2 qArea) (hV : MemLp v 2 qArea)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) :
    let P := Function.update (fun r : ℝ =>
      freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
    inner ℂ (hV.toLp v) (originalGreenSphericalOperator Γ l s hs (hU.toLp u) -
        originalGreenSphericalOperator Γ l w hw (hU.toLp u)) =
      ∫ q, inner ℂ (v q) (∫ y in D,
        orbitRegularizedGreenDifferenceKernel l.group P q (π y) * u (π y)) ∂qArea := by
  let P := Function.update (fun r : ℝ =>
    freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
  let R (t : ℝ) (q : Q) (y : ℍ) :=
    orbitHyperbolicGreenKernel l.group (t : ℂ) q (π y) * u (π y)
  let F (t : ℝ) (q : Q) := inner ℂ (v q) (∫ y in D, R t q y)
  change _ = ∫ q, inner ℂ (v q) (∫ y in D,
    orbitRegularizedGreenDifferenceKernel l.group P q (π y) * u (π y)) ∂qArea
  rw [inner_sub_right,original_green_spherical_operator_inner_dirichlet Γ l s hs
    u v hu hv hcu hcv hU hV M hM,original_green_spherical_operator_inner_dirichlet Γ l w hw
    u v hu hv hcu hcv hU hV M hM]
  change (∫ q, F s q ∂qArea) - (∫ q, F w q ∂qArea) = _
  rw [← integral_sub (original_dirichlet_outer_integrable Γ l s hs u v hu hv hcv M hM)
    (original_dirichlet_outer_integrable Γ l w hw u v hu hv hcv M hM)]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group q
  change inner ℂ (v (π z)) (∫ y in D, R s (π z) y) -
    inner ℂ (v (π z)) (∫ y in D, R w (π z) y) = _
  rw [← inner_sub_right,← integral_sub
    (original_dirichlet_row_integrable Γ l s hs z u hu.measurable M hM)
    (original_dirichlet_row_integrable Γ l w hw z u hu.measurable M hM)]
  apply congrArg (fun t : ℂ => inner ℂ (v (π z)) t)
  apply integral_congr_ae
  filter_upwards [actual_projection_fibre_null Γ l (π z)] with y hy
  rw [show orbitRegularizedGreenDifferenceKernel l.group P (π z) (π y) = _ from
    actual_regularized_green_difference_off_diagonal l.group s w hs hw c (π z) (π y) hy]
  exact (sub_mul _ _ _).symm

end WP.V5.Spectral.SchulzeExact
