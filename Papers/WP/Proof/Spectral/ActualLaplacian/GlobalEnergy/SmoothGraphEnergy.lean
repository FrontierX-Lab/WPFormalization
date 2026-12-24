import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.CutoffGraphEnergy
import Papers.WP.Proof.Spectral.ActualLaplacian.QuotientSmoothCutoffs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform real cutoffs recover the global physical energy from the original
weak Green identity, without making a priori form-domain assumptions. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem actual_gradient_density_cutoff_at_one
    (u : ActualPDE.Surface Γ → ℂ) (χ : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hχ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ fun q => (χ q : ℂ))
      UpperHalfPlane.upperHalfPlaneSet)
    (hF : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ) * u q))
      UpperHalfPlane.upperHalfPlaneSet)
    (hOne : ∀ q, χ q ≤ 1) (q : ActualPDE.Surface Γ) (hq : χ q = 1) :
    complexSurfaceGradientDensity Γ (fun q => (χ q : ℂ) * u q) hF q =
      complexSurfaceGradientDensity Γ u hu q := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  let U := ActualPDE.zeroExtendedLift Γ u
  let C := ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ))
  let c (w : ℂ) := (C w).re
  have hC : (fun w => (c w : ℂ)) = C := by
    funext w
    by_cases hw : 0 < w.im <;> simp [C, c, ActualPDE.zeroExtendedLift, hw]
  have hValue : C (z : ℂ) = 1 := by
    rw [show C (z : ℂ) = (χ (OrbitSurface.projection Γ z) : ℂ) from
      actual_complex_lift_projection Γ (fun q => (χ q : ℂ)) z, hq, Complex.ofReal_one]
  have hMax : IsLocalMax c (z : ℂ) := by
    apply Eventually.of_forall
    intro w
    have hc : c (z : ℂ) = 1 := by simp [c, hValue]
    rw [hc]
    by_cases hw : 0 < w.im
    · simpa [c, C, ActualPDE.zeroExtendedLift, hw] using hOne (OrbitSurface.projection Γ ⟨w, hw⟩)
    · simp [c, C, ActualPDE.zeroExtendedLift, hw]
  have hDχ : DifferentiableAt ℝ C (z : ℂ) :=
    (hχ.differentiableOn (by simp) _ z.im_pos).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hc : DifferentiableAt ℝ c (z : ℂ) :=
    (Complex.reCLM.hasFDerivAt.comp (z : ℂ) hDχ.hasFDerivAt).differentiableAt
  have hD : fderiv ℝ C (z : ℂ) = 0 := by
    rw [← hC]
    have h := (Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) hc.hasFDerivAt).fderiv
    simpa [Function.comp_def, hMax.fderiv_eq_zero] using h
  have hDu : DifferentiableAt ℝ U (z : ℂ) :=
    (hu.differentiableOn (by simp) _ z.im_pos).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hLift : ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ) * u q) =
      fun w => C w * U w := by
    funext w
    by_cases hw : 0 < w.im <;> simp [U, C, ActualPDE.zeroExtendedLift, hw]
  rw [complexSurfaceGradientDensity_projection, complexSurfaceGradientDensity_projection, hLift,
    fderiv_fun_mul hDχ hDu, hD, hValue, one_smul, smul_zero, add_zero]

/-- The global energy of an original smooth graph representative is finite and
bounded by the real graph pairing, obtained by actual smooth cutoff exhaustion. -/
theorem actual_smooth_graph_gradient_energy_le
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z)) :
    let e := complexSurfaceGradientDensity Γ u (hu.1.of_le (by simp))
    Integrable e (ActualPDE.surfaceArea Γ) ∧
      (∫ q, e q ∂ActualPDE.surfaceArea Γ) ≤
        (inner ℂ (hu.2.toLp u) (hv.toLp v)).re := by
  intro e
  let μ := ActualPDE.surfaceArea Γ
  obtain ⟨C, hC, χ, hχ⟩ := exists_actual_smooth_cutoffs Γ
  let f (n : ℕ) (q : ActualPDE.Surface Γ) := (χ n q : ℂ) * u q
  have hF (n : ℕ) : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (f n))
      UpperHalfPlane.upperHalfPlaneSet := by
    have h := (actual_smooth_cutoff_mul Γ u hu (χ n) (hχ n).2.2.1 (hχ n).1 1 one_ne_zero).1.1
    change ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (f n)) ActualPDE.upperHalfPlaneSet
    simpa only [f, pow_one] using h.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  let eF (n : ℕ) := complexSurfaceGradientDensity Γ (f n) (hF n)
  let eC (n : ℕ) := complexSurfaceGradientDensity Γ (fun q => (χ n q : ℂ))
    ((hχ n).2.2.1.of_le (by simp))
  have hFcomp (n : ℕ) : HasCompactSupport (f n) := by
    simpa only [pow_one] using
      (actual_smooth_cutoff_mul Γ u hu (χ n) (hχ n).2.2.1 (hχ n).1 1 one_ne_zero).2
  have hCcomp (n : ℕ) : HasCompactSupport (fun q => (χ n q : ℂ)) :=
    (hχ n).1.comp_left Complex.ofReal_zero
  have hFCont (n : ℕ) : Continuous (eF n) := continuous_complexSurfaceGradientDensity Γ (f n) (hF n)
  have hFInt (n : ℕ) : Integrable (eF n) μ :=
    (hFCont n).integrable_of_hasCompactSupport
      (actual_gradient_density_hasCompactSupport Γ (f n) (hF n) (hFcomp n))
  have hUCont := actual_complex_surface_continuous Γ u (hu.1.of_le (by simp))
  let mass (q : ActualPDE.Surface Γ) := ‖u q‖ ^ 2
  have hm : Integrable mass μ := (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  let d (n : ℕ) (q : ActualPDE.Surface Γ) := eC n q * mass q
  have hd (n : ℕ) : Integrable (d n) μ :=
    ((continuous_complexSurfaceGradientDensity Γ (fun q => (χ n q : ℂ)) _).mul
      ((hUCont.norm.pow 2))).integrable_of_hasCompactSupport
      ((actual_gradient_density_hasCompactSupport Γ _ _ (hCcomp n)).mul_right)
  have hF₀ (n : ℕ) (q : ActualPDE.Surface Γ) : 0 ≤ eF n q := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    rw [show eF n (OrbitSurface.projection Γ z) = _ from
      complexSurfaceGradientDensity_projection Γ (f n) (hF n) z]
    positivity
  have hC₀ (n : ℕ) (q : ActualPDE.Surface Γ) : 0 ≤ eC n q := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    rw [show eC n (OrbitSurface.projection Γ z) = _ from
      complexSurfaceGradientDensity_projection Γ (fun q => (χ n q : ℂ)) _ z]
    positivity
  have hCbound (n : ℕ) (q : ActualPDE.Surface Γ) :
      eC n q ≤ 2 * (C / ((n : ℝ) + 1)) ^ 2 := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    have h := (hχ n).2.2.2.1 z
    rw [hyperbolicGradientPair_self_re] at h
    exact (show eC n (OrbitSurface.projection Γ z) = _ from
      complexSurfaceGradientDensity_projection Γ (fun q => (χ n q : ℂ)) _ z).le.trans h
  have hdLim : Tendsto (fun n => ∫ q, d n q ∂μ) atTop (𝓝 0) := by
    have hScale : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [← mul_div_assoc, mul_one, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    have hlim : Tendsto (fun n : ℕ => (2 * (C / ((n : ℝ) + 1)) ^ 2) * ∫ q, mass q ∂μ)
        atTop (𝓝 0) := by simpa using ((hScale.pow 2).const_mul 2).mul_const (∫ q, mass q ∂μ)
    apply squeeze_zero (fun n => integral_nonneg fun q => mul_nonneg (hC₀ n q) (sq_nonneg _)) _ hlim
    intro n
    rw [← integral_const_mul]
    apply integral_mono_ae (hd n) (hm.const_mul _)
    exact Eventually.of_forall fun q => mul_le_mul_of_nonneg_right (hCbound n q) (sq_nonneg _)
  let g (q : ActualPDE.Surface Γ) : ℂ := conj (u q) * v q
  let gz (n : ℕ) (q : ActualPDE.Surface Γ) : ℂ := (χ n q : ℂ) ^ 2 * g q
  have hχC (n : ℕ) : Continuous (fun q => (χ n q : ℂ)) :=
    actual_complex_surface_continuous Γ _ ((hχ n).2.2.1.of_le (by simp))
  have hgM : AEStronglyMeasurable g μ :=
    (Complex.continuous_conj.comp hUCont).aestronglyMeasurable.mul hv.aestronglyMeasurable
  let dom (q : ActualPDE.Surface Γ) := (‖u q‖ ^ 2 + ‖v q‖ ^ 2) / 2
  have hDomI : Integrable dom μ :=
    (hm.add ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)).div_const 2
  have hgz : Tendsto (fun n => ∫ q, gz n q ∂μ) atTop (𝓝 (∫ q, g q ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence dom
      (fun n => (((hχC n).pow 2).aestronglyMeasurable).mul hgM) hDomI
    · intro n
      filter_upwards with q
      have hBounds := (hχ n).2.1 q
      have hNorm : ‖(χ n q : ℂ)‖ ^ 2 ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBounds.1]
        exact pow_le_one₀ hBounds.1 hBounds.2
      calc
        ‖gz n q‖ = ‖(χ n q : ℂ)‖ ^ 2 * (‖u q‖ * ‖v q‖) := by
          simp only [gz, g, norm_mul, norm_pow, Complex.norm_conj]
        _ ≤ ‖u q‖ * ‖v q‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hNorm (by positivity)
        _ ≤ dom q := by dsimp only [dom]; nlinarith only [sq_nonneg (‖u q‖ - ‖v q‖)]
    · filter_upwards with q
      apply tendsto_const_nhds.congr'
      filter_upwards [(hχ 0).2.2.2.2 q] with n hn
      simp [hn]
  have hEnergy (n : ℕ) : (∫ q, eF n q ∂μ) = (∫ q, gz n q ∂μ).re + ∫ q, d n q ∂μ :=
    actual_smooth_cutoff_graph_energy Γ u v hu hv hΔ (χ n) (hχ n).2.2.1 (hχ n).1
  have hIntLim : Tendsto (fun n => ∫ q, eF n q ∂μ) atTop (𝓝 (∫ q, g q ∂μ).re) := by
    simp_rw [hEnergy]
    simpa only [add_zero, Function.comp_def] using
      (Complex.continuous_re.continuousAt.tendsto.comp hgz).add hdLim
  have hEventually (q : ActualPDE.Surface Γ) : ∀ᶠ n in atTop, eF n q = e q := by
    filter_upwards [(hχ 0).2.2.2.2 q] with n hn
    exact actual_gradient_density_cutoff_at_one Γ u (χ n) (hu.1.of_le (by simp))
      ((hχ n).2.2.1.of_le (by simp)) (hF n) (fun y => ((hχ n).2.1 y).2) q hn
  have heC : Continuous e := continuous_complexSurfaceGradientDensity Γ u (hu.1.of_le (by simp))
  have he₀ (q : ActualPDE.Surface Γ) : 0 ≤ e q := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    rw [show e (OrbitSurface.projection Γ z) = _ from
      complexSurfaceGradientDensity_projection Γ u _ z]
    positivity
  have hENlim : Tendsto (fun n => ∫⁻ q, ENNReal.ofReal (eF n q) ∂μ) atTop
      (𝓝 (ENNReal.ofReal (∫ q, g q ∂μ).re)) := by
    have hEq (n : ℕ) : ENNReal.ofReal (∫ q, eF n q ∂μ) =
        ∫⁻ q, ENNReal.ofReal (eF n q) ∂μ := by
      have h₀ : 0 ≤ᵐ[μ] eF n := Eventually.of_forall (hF₀ n)
      rw [integral_eq_lintegral_of_nonneg_ae h₀ (hFInt n).aestronglyMeasurable,
        ENNReal.ofReal_toReal ((hasFiniteIntegral_iff_ofReal h₀).mp (hFInt n).2).ne]
    simpa only [Function.comp_def, hEq] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hIntLim
  have hFatou : (∫⁻ q, ENNReal.ofReal (e q) ∂μ) ≤ ENNReal.ofReal (∫ q, g q ∂μ).re := by
    calc
      _ = ∫⁻ q, liminf (fun n => ENNReal.ofReal (eF n q)) atTop ∂μ := by
        apply lintegral_congr
        intro q
        exact (tendsto_const_nhds.congr' ((hEventually q).mono fun n h => congrArg ENNReal.ofReal h.symm)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ q, ENNReal.ofReal (eF n q) ∂μ) atTop :=
        lintegral_liminf_le (fun n => (hFCont n).measurable.ennreal_ofReal)
      _ = _ := hENlim.liminf_eq
  have heI : Integrable e μ :=
    ⟨heC.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall he₀)).mpr
      (lt_of_le_of_lt hFatou ENNReal.ofReal_lt_top)⟩
  refine ⟨heI, ?_⟩
  have hVal : 0 ≤ (∫ q, g q ∂μ).re :=
    ge_of_tendsto' hIntLim (fun n => integral_nonneg (hF₀ n))
  have hGraph : (∫ q, g q ∂μ) = inner ℂ (hu.2.toLp u) (hv.toLp v) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hu.2, MemLp.coeFn_toLp hv] with q hU hV
    rw [hU, hV]
    exact (RCLike.inner_apply' (u q) (v q)).symm
  rw [← hGraph, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall he₀) heI.1,
    ← ENNReal.toReal_ofReal hVal]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hFatou

end WP.V5.Task2.CriticalMoving.ActualOperator
