import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.CompactGradientPair

/-! The exact integrated cutoff identity for arbitrary original smooth
graph pairs, with only the test function required to be compactly supported. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Multiplication by a real compact quotient cutoff preserves actual
smooth square integrability. -/
theorem actual_smooth_cutoff_mul
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (χ : ActualPDE.Surface Γ → ℝ)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ fun q => (χ q : ℂ))
      ActualPDE.upperHalfPlaneSet)
    (hχK : HasCompactSupport χ) (j : ℕ) (hj : j ≠ 0) :
    let f (q : ActualPDE.Surface Γ) : ℂ := (χ q : ℂ) ^ j * u q
    ActualPDE.IsSmoothSquareIntegrable Γ f ∧ HasCompactSupport f := by
  intro f
  have hFK : HasCompactSupport f := by
    apply hχK.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro q hq
    exact fun h0 => hq (by simp [f, h0, zero_pow hj])
  have hLift :
      ActualPDE.zeroExtendedLift Γ f = fun z =>
        (ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ)) z) ^ j *
          ActualPDE.zeroExtendedLift Γ u z := by
    funext z
    by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift, f, hz]
  have hF : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ f) ActualPDE.upperHalfPlaneSet := by
    rw [hLift]
    exact (hχ.pow j).mul hu.1
  have hCont : Continuous f := actual_complex_surface_continuous Γ f (hF.of_le (by simp))
  exact ⟨⟨hF, hCont.memLp_of_hasCompactSupport hFK⟩, hFK⟩

/-- Integrated cutoff energy equals the original compact-test Green pairing
plus the exact cutoff-gradient error. -/
theorem actual_smooth_cutoff_graph_energy
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z))
    (χ : ActualPDE.Surface Γ → ℝ)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ fun q => (χ q : ℂ))
      ActualPDE.upperHalfPlaneSet)
    (hχK : HasCompactSupport χ) :
    let f (q : ActualPDE.Surface Γ) : ℂ := (χ q : ℂ) * u q
    let hF : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) ActualPDE.upperHalfPlaneSet :=
      (by
        have h := (actual_smooth_cutoff_mul Γ u hu χ hχ hχK 1 one_ne_zero).1.1
        simpa only [pow_one] using (h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)))
    let hC : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ)))
        ActualPDE.upperHalfPlaneSet := hχ.of_le (by simp)
    (∫ q, complexSurfaceGradientDensity Γ f hF q ∂ActualPDE.surfaceArea Γ) =
      (∫ q, (χ q : ℂ) ^ 2 * (conj (u q) * v q) ∂ActualPDE.surfaceArea Γ).re +
      ∫ q, complexSurfaceGradientDensity Γ (fun q => (χ q : ℂ)) hC q *
        ‖u q‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
  intro f hF hC
  let test (q : ActualPDE.Surface Γ) : ℂ := (χ q : ℂ) ^ 2 * u q
  let π := OrbitSurface.projection Γ
  let μ := ActualPDE.surfaceArea Γ
  let ν := volume.restrict (OrbitSurface.fundamentalDomain Γ)
  let U := ActualPDE.zeroExtendedLift Γ u
  let V := ActualPDE.zeroExtendedLift Γ f
  let W := ActualPDE.zeroExtendedLift Γ test
  let C := ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ))
  let c (z : ℂ) : ℝ := (C z).re
  let e (q : ActualPDE.Surface Γ) := complexSurfaceGradientDensity Γ f hF q
  let d (q : ActualPDE.Surface Γ) :=
    complexSurfaceGradientDensity Γ (fun q => (χ q : ℂ)) hC q * ‖u q‖ ^ 2
  obtain ⟨hVB, hVK⟩ := actual_smooth_cutoff_mul Γ u hu χ hχ hχK 1 one_ne_zero
  have hVK' : HasCompactSupport f := by simpa only [pow_one] using hVK
  obtain ⟨hT, hTK⟩ := actual_smooth_cutoff_mul Γ u hu χ hχ hχK 2 (by norm_num)
  have hUc := actual_complex_surface_continuous Γ u (hu.1.of_le (by simp))
  have hCK : HasCompactSupport (fun q => (χ q : ℂ)) :=
    hχK.comp_left Complex.ofReal_zero
  have heC := continuous_complexSurfaceGradientDensity Γ f hF
  have hdC : Continuous d :=
    (continuous_complexSurfaceGradientDensity Γ (fun q => (χ q : ℂ)) hC).mul (hUc.norm.pow 2)
  have he : Integrable e μ := heC.integrable_of_hasCompactSupport
    (actual_gradient_density_hasCompactSupport Γ f hF hVK')
  have hdK := actual_gradient_density_hasCompactSupport Γ (fun q => (χ q : ℂ)) hC hCK
  have hd : Integrable d μ := hdC.integrable_of_hasCompactSupport hdK.mul_right
  have hμ : μ = Measure.map π ν :=
    OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)
  have hπ : MeasurePreserving π ν μ :=
    ⟨OrbitSurface.measurable_projection Γ, hμ.symm⟩
  have hMap (g : ActualPDE.Surface Γ → ℝ) (hg : Integrable g μ) :
      (∫ z, g (π z) ∂ν) = ∫ q, g q ∂μ := by
    rw [hμ] at hg ⊢
    exact (integral_map hπ.measurable.aemeasurable hg.aestronglyMeasurable).symm
  have hVC : V = fun w => C w * U w := by
    funext w
    by_cases hw : 0 < w.im <;> simp [V, C, U, f, ActualPDE.zeroExtendedLift, hw]
  have hWC : W = fun w => C w ^ 2 * U w := by
    funext w
    by_cases hw : 0 < w.im <;> simp [W, C, U, test, ActualPDE.zeroExtendedLift, hw]
  have hCC : (fun w => (c w : ℂ)) = C := by
    funext w
    by_cases hw : 0 < w.im <;> simp [C, c, ActualPDE.zeroExtendedLift, hw]
  have hUp : IsOpen ActualPDE.upperHalfPlaneSet := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hPoint (z : ℍ) : e (π z) =
      (hyperbolicGradientPair W U z).re + d (π z) := by
    have hz : (z : ℂ) ∈ ActualPDE.upperHalfPlaneSet := z.im_pos
    have hCd : DifferentiableAt ℝ C (z : ℂ) :=
      (hχ.contDiffAt (hUp.mem_nhds hz)).differentiableAt (by simp)
    have hUd : DifferentiableAt ℝ U (z : ℂ) :=
      (hu.1.contDiffAt (hUp.mem_nhds hz)).differentiableAt (by simp)
    have hc : DifferentiableAt ℝ c (z : ℂ) :=
      (Complex.reCLM.hasFDerivAt.comp (z : ℂ) hCd.hasFDerivAt).differentiableAt
    have h := hyperbolicGradientPair_cutoff_identity z hc hUd
    simp_rw [congrFun hCC] at h
    rw [← hVC, ← hWC] at h
    change complexSurfaceGradientDensity Γ f hF (OrbitSurface.projection Γ z) =
      (hyperbolicGradientPair W U z).re +
        complexSurfaceGradientDensity Γ (fun q => (χ q : ℂ)) hC (OrbitSurface.projection Γ z) *
          ‖u (OrbitSurface.projection Γ z)‖ ^ 2
    rw [complexSurfaceGradientDensity_projection Γ f hF z,
      complexSurfaceGradientDensity_projection Γ (fun q => (χ q : ℂ)) hC z]
    simpa only [hyperbolicGradientPair_self_re, V, U, C, actual_complex_lift_projection] using h
  have hPair : Integrable (fun z : ℍ => hyperbolicGradientPair W U z) ν :=
    integrable_actual_compact_gradient_pair Γ test u (hT.1.of_le (by simp))
      (hu.1.of_le (by simp)) hTK
  have hGreen := quotient_compact_green Γ test u v hT hu hTK hv.aestronglyMeasurable hΔ
  have hTest (q : ActualPDE.Surface Γ) :
      conj (test q) * v q = (χ q : ℂ) ^ 2 * (conj (u q) * v q) := by
    simp [test, map_mul, map_pow, mul_assoc]
  simp_rw [hTest] at hGreen
  have hGreenRe : (∫ q, (χ q : ℂ) ^ 2 * (conj (u q) * v q) ∂μ).re =
      ∫ z, (hyperbolicGradientPair W U z).re ∂ν := by
    rw [hGreen]
    exact (integral_re hPair).symm
  change (∫ q, e q ∂μ) = _ + ∫ q, d q ∂μ
  have hPair' : Integrable (fun z => (hyperbolicGradientPair W U z).re) ν := hPair.re
  have hdπ : Integrable (fun z => d (π z)) ν := hπ.integrable_comp_of_integrable hd
  rw [← hMap e he, ← hMap d hd, hGreenRe, ← integral_add hPair' hdπ]
  exact integral_congr_ae (Eventually.of_forall hPoint)

end WP.V5.Task2.CriticalMoving.ActualOperator
