import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.CutoffIdentity
import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexCollarEnergy

/-! Integrability of a compact test gradient pairing on the original area. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem norm_hyperbolicGradientPair_le (F U : ℂ → ℂ) (z : ℍ) :
    ‖hyperbolicGradientPair F U z‖ ≤
      ((hyperbolicGradientPair F F z).re + (hyperbolicGradientPair U U z).re) / 2 := by
  let a := ‖fderiv ℝ F (z : ℂ) (1 : ℂ)‖
  let b := ‖fderiv ℝ F (z : ℂ) Complex.I‖
  let c := ‖fderiv ℝ U (z : ℂ) (1 : ℂ)‖
  let d := ‖fderiv ℝ U (z : ℂ) Complex.I‖
  rw [hyperbolicGradientPair_self_re, hyperbolicGradientPair_self_re]
  calc
    _ = z.im ^ 2 * ‖gradientPair (fderiv ℝ F (z : ℂ)) (fderiv ℝ U (z : ℂ))‖ := by
      unfold hyperbolicGradientPair
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ ≤ z.im ^ 2 * (a * c + b * d) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold gradientPair
      simpa only [norm_mul, Complex.norm_conj, a, b, c, d] using
        norm_add_le (conj (fderiv ℝ F (z : ℂ) 1) * fderiv ℝ U (z : ℂ) 1)
          (conj (fderiv ℝ F (z : ℂ) Complex.I) * fderiv ℝ U (z : ℂ) Complex.I)
    _ ≤ _ := by
      have h : a * c + b * d ≤ (a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2)) / 2 := by
        nlinarith only [sq_nonneg (a - c), sq_nonneg (b - d)]
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg z.im)).trans_eq (by
        dsimp only [a,b,c,d]
        ring)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem fderiv_actual_lift_eq_zero_off_support
    (f : ActualPDE.Surface Γ → ℂ) (z : ℍ) (hz : OrbitSurface.projection Γ z ∉ tsupport f) :
    fderiv ℝ (ActualPDE.zeroExtendedLift Γ f) (z : ℂ) = 0 := by
  let O := OrbitSurface.projection Γ ⁻¹' (tsupport f)ᶜ
  have hO : IsOpen O := (isClosed_tsupport f).isOpen_compl.preimage (OrbitSurface.continuous_projection Γ)
  have hLoc : ActualPDE.zeroExtendedLift Γ f =ᶠ[𝓝 (z : ℂ)] 0 := by
    filter_upwards [(UpperHalfPlane.isOpenEmbedding_coe.isOpenMap O hO).mem_nhds
      (mem_image_of_mem UpperHalfPlane.coe (show z ∈ O from hz))] with w hw
    obtain ⟨a, ha, rfl⟩ := hw
    rw [actual_complex_lift_projection]
    exact image_eq_zero_of_notMem_tsupport ha
  rw [hLoc.fderiv_eq, fderiv_zero]
  rfl

/-- The original quotient local square-gradient density has the compact
support of its function. -/
theorem actual_gradient_density_hasCompactSupport
    (f : ActualPDE.Surface Γ → ℂ)
    (hf : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet)
    (hfC : HasCompactSupport f) : HasCompactSupport (complexSurfaceGradientDensity Γ f hf) := by
  apply hfC.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_tsupport f)
  intro q hq
  by_contra hNot
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  apply hq
  rw [complexSurfaceGradientDensity_projection, fderiv_actual_lift_eq_zero_off_support Γ f z hNot]
  simp

/-- The genuine conformal gradient pairing is integrable against the original
fundamental-domain measure when the test function has compact support. -/
theorem integrable_actual_compact_gradient_pair
    (f u : ActualPDE.Surface Γ → ℂ)
    (hf : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hfC : HasCompactSupport f) :
    Integrable (fun z : ℍ => hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ f)
      (ActualPDE.zeroExtendedLift Γ u) z) (volume.restrict (OrbitSurface.fundamentalDomain Γ)) := by
  let F := ActualPDE.zeroExtendedLift Γ f
  let U := ActualPDE.zeroExtendedLift Γ u
  let π := OrbitSurface.projection Γ
  let S := tsupport f
  let ν := volume.restrict (OrbitSurface.fundamentalDomain Γ)
  let e (q : ActualPDE.Surface Γ) :=
    (complexSurfaceGradientDensity Γ f hf q + complexSurfaceGradientDensity Γ u hu q) / 2
  have he : Continuous e :=
    ((continuous_complexSurfaceGradientDensity Γ f hf).add
      (continuous_complexSurfaceGradientDensity Γ u hu)).div_const 2
  have heI : Integrable (S.indicator e) (OrbitSurface.area Γ) :=
    (integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
      (he.continuousOn.integrableOn_compact hfC)
  have hμ : MeasurePreserving π ν (OrbitSurface.area Γ) :=
    ⟨OrbitSurface.measurable_projection Γ,
      (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm⟩
  apply (hμ.integrable_comp_of_integrable heI).mono'
  · have hF : Continuous (fun z : ℍ => fderiv ℝ F (z : ℂ)) :=
      (hf.continuousOn_fderiv_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet le_rfl).comp_continuous
        UpperHalfPlane.continuous_coe (fun z : ℍ => z.im_pos)
    have hU : Continuous (fun z : ℍ => fderiv ℝ U (z : ℂ)) :=
      (hu.continuousOn_fderiv_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet le_rfl).comp_continuous
        UpperHalfPlane.continuous_coe (fun z : ℍ => z.im_pos)
    have hf₁ := hF.clm_apply (continuous_const : Continuous (fun _ : ℍ => (1 : ℂ)))
    have hf₂ := hF.clm_apply (continuous_const : Continuous (fun _ : ℍ => Complex.I))
    have hu₁ := hU.clm_apply (continuous_const : Continuous (fun _ : ℍ => (1 : ℂ)))
    have hu₂ := hU.clm_apply (continuous_const : Continuous (fun _ : ℍ => Complex.I))
    have hY : Continuous (fun z : ℍ => ((z.im ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow 2)
    exact (hY.mul (((Complex.continuous_conj.comp hf₁).mul hu₁).add
      ((Complex.continuous_conj.comp hf₂).mul hu₂))).aestronglyMeasurable
  · filter_upwards with z
    change ‖hyperbolicGradientPair F U z‖ ≤ S.indicator e (π z)
    by_cases hz : π z ∈ S
    · rw [indicator_of_mem hz]
      have h := norm_hyperbolicGradientPair_le F U z
      rw [hyperbolicGradientPair_self_re, hyperbolicGradientPair_self_re] at h
      simpa only [e, F, U, π, complexSurfaceGradientDensity_projection] using h
    · rw [indicator_of_notMem hz]
      have hzero : fderiv ℝ F (z : ℂ) = 0 := fderiv_actual_lift_eq_zero_off_support Γ f z hz
      simp [hyperbolicGradientPair, gradientPair, hzero]

end WP.V5.Task2.CriticalMoving.ActualOperator
