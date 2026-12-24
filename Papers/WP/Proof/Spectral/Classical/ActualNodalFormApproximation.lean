import Papers.WP.Proof.Spectral.Classical.ActualNodalCutoffError
import Papers.WP.Proof.Spectral.Classical.ActualNodalMassApproximation
import Papers.WP.Proof.Spectral.Classical.ActualEigenCutoffRayleigh
import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.SmoothGraphEnergy

/-! Compact tests approximate the actual mass and exact Rayleigh energy of one nodal piece. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving.ActualOperator

attribute [local instance] Classical.propDecidable

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_gradient_density_congr
    {f g : ActualPDE.Surface Γ → ℂ} (h : f = g)
    (hf : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet)
    (hg : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ g) UpperHalfPlane.upperHalfPlaneSet) :
    complexSurfaceGradientDensity Γ f hf = complexSurfaceGradientDensity Γ g hg := by
  subst g
  rfl

/-- On any nonempty positive component of a real eigenfunction, compact
smooth tests converge to its restriction in mass and to the same exact
eigenvalue times that mass in gradient energy. -/
theorem actual_positive_eigencomponent_form_approximation
    (lam : ℝ) (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ lam u)
    (huReal : ∀ p, (u p).im = 0) (x : ActualPDE.Surface Γ) (hx : 0 < (u x).re) :
    let D := connectedComponentIn {p : ActualPDE.Surface Γ | 0 < (u p).re} x
    let v := D.indicator u
    let m := ∫ p, ‖v p‖ ^ 2 ∂ActualPDE.surfaceArea Γ
    0 < m ∧ ∃ (w : ℕ → ActualPDE.Surface Γ → ℂ)
      (hw : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (w n)),
      (∀ n, HasCompactSupport (w n) ∧ tsupport (w n) ⊆ D) ∧
      (∀ n p, (w n p).im = 0 ∧ 0 ≤ (w n p).re ∧ ‖w n p‖ ≤ ‖v p‖) ∧
      (∀ p, ∀ᶠ n in atTop, w n p = v p) ∧
      Tendsto (fun n => ∫ p, ‖w n p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) atTop (𝓝 m) ∧
      Tendsto (fun n => ∫ p,
        complexSurfaceGradientDensity Γ (w n) ((hw n).1.of_le (by simp)) p ∂ActualPDE.surfaceArea Γ)
        atTop (𝓝 (lam * m)) := by
  intro D v m
  let μ := ActualPDE.surfaceArea Γ
  let U : Set (ActualPDE.Surface Γ) := {p | 0 < (u p).re}
  have hDU : D ⊆ U := connectedComponentIn_subset U x
  obtain ⟨hv,hvNe,_,_,_,_⟩ := actual_positive_component_L2_approximation Γ u hu.1 x hx
  have hMass : 0 < m := by
    change 0 < ∫ p, ‖v p‖ ^ 2 ∂μ
    rw [← complexLp_norm_sq_eq_integral hv]
    exact sq_pos_of_pos (norm_pos_iff.mpr hvNe)
  have hGrad := (actual_smooth_graph_gradient_energy_le Γ u
    (fun p => (lam : ℂ) * u p) hu.1 (hu.1.2.const_smul (lam : ℂ)) hu.2).1
  obtain ⟨C, hC, χ, hχ⟩ := exists_actual_smooth_cutoffs Γ
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  let ψ (n : ℕ) (t : ℝ) : ℝ := Real.smoothTransition ((t - ε n) / ε n)
  let r (n : ℕ) (p : ActualPDE.Surface Γ) : ℝ := if p ∈ D then χ n p * ψ n (u p).re else 0
  let η (n : ℕ) (p : ActualPDE.Surface Γ) : ℂ :=
    if p ∈ D then ((χ n p * ψ n (u p).re : ℝ) : ℂ) else 0
  have hEtaEq (n : ℕ) : (fun p => (r n p : ℂ)) = η n := by
    funext p
    by_cases hp : p ∈ D <;> simp [r, η, hp]
  have hη (n : ℕ) : ActualPDE.IsSmoothSquareIntegrable Γ (η n) ∧
      HasCompactSupport (η n) ∧ tsupport (η n) ⊆ D := by
    let F : ℂ → ℂ := fun z => (ψ n z.re : ℂ)
    have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp ((Complex.reCLM.contDiff.sub contDiff_const).div_const _))
    have hF₀ (z : ℂ) (hz : z.re ≤ ε n) : F z = 0 := by
      change (Real.smoothTransition ((z.re - ε n) / ε n) : ℂ) = 0
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (hε n).le), Complex.ofReal_zero]
    have h := actual_positive_component_compact_cutoff Γ u (fun p => (χ n p : ℂ)) hu.1.1
      (hχ n).2.2.1 ((hχ n).1.comp_left Complex.ofReal_zero) x hx (ε n) (hε n) F hF hF₀
    have hEq : (fun p : ActualPDE.Surface Γ => if p ∈ D then (χ n p : ℂ) * F (u p) else 0) =
        η n := by
      funext p
      by_cases hp : p ∈ D <;> simp [η,r,F,hp]
    exact hEq ▸ h
  have hrTop (n : ℕ) : HasCompactSupport (fun p => (r n p : ℂ)) ∧
      tsupport (fun p => (r n p : ℂ)) ⊆ D := (hEtaEq n).symm ▸ (hη n).2
  have hrSmooth (n : ℕ) : ContDiffOn ℝ ∞
      (ActualPDE.zeroExtendedLift Γ fun p => (r n p : ℂ)) UpperHalfPlane.upperHalfPlaneSet :=
    (hEtaEq n).symm ▸ (hη n).1.1
  have hrK (n : ℕ) : HasCompactSupport (r n) := by
    have h := (hrTop n).1.comp_left Complex.zero_re
    simpa only [Function.comp_def, Complex.ofReal_re] using h
  let w (n : ℕ) (p : ActualPDE.Surface Γ) : ℂ := (r n p : ℂ) * u p
  have hw (n : ℕ) : ActualPDE.IsSmoothSquareIntegrable Γ (w n) := by
    simpa only [pow_one] using
      (actual_smooth_cutoff_mul Γ u hu.1 (r n) (hrSmooth n) (hrK n) 1 one_ne_zero).1
  have hwSupport (n : ℕ) : HasCompactSupport (w n) ∧ tsupport (w n) ⊆ D :=
    ⟨(hrTop n).1.mul_right, tsupport_mul_subset_left.trans (hrTop n).2⟩
  have hrB (n : ℕ) (p : ActualPDE.Surface Γ) : 0 ≤ r n p ∧ r n p ≤ 1 := by
    by_cases hp : p ∈ D
    · rw [show r n p = χ n p * ψ n (u p).re from ite_eq_left hp]
      refine ⟨mul_nonneg ((hχ n).2.1 p).1 (Real.smoothTransition.nonneg _), ?_⟩
      have h := mul_le_mul_of_nonneg_right ((hχ n).2.1 p).2 (Real.smoothTransition.nonneg
        (((u p).re - ε n) / ε n))
      exact (by simpa only [one_mul] using h : χ n p * ψ n (u p).re ≤ ψ n (u p).re).trans
        (Real.smoothTransition.le_one _)
    · simp [r,hp]
  have hwB (n : ℕ) (p : ActualPDE.Surface Γ) :
      (w n p).im = 0 ∧ 0 ≤ (w n p).re ∧ ‖w n p‖ ≤ ‖v p‖ := by
    by_cases hp : p ∈ D
    · change (((r n p : ℝ) : ℂ) * u p).im = 0 ∧
        0 ≤ (((r n p : ℝ) : ℂ) * u p).re ∧ ‖((r n p : ℝ) : ℂ) * u p‖ ≤ ‖v p‖
      rw [Complex.im_ofReal_mul, huReal, mul_zero, Complex.re_ofReal_mul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrB n p).1]
      refine ⟨rfl, mul_nonneg (hrB n p).1 (hDU hp).le, ?_⟩
      rw [show v p = u p from Set.indicator_of_mem hp _]
      exact mul_le_of_le_one_left (norm_nonneg _) (hrB n p).2
    · simp [w,r,v,hp]
  have hEventually (p : ActualPDE.Surface Γ) : ∀ᶠ n in atTop, w n p = v p := by
    by_cases hp : p ∈ D
    · filter_upwards [(hχ 0).2.2.2.2 p, hε₀.eventually (gt_mem_nhds (hDU hp))] with n hn hlt
      have hOne : 1 ≤ ((u p).re - ε n) / ε n :=
        (le_div_iff₀ (hε n)).mpr (by linarith only [hlt])
      simp [w,r,ψ,v,hp,hn,Real.smoothTransition.one_of_one_le hOne]
    · exact Eventually.of_forall fun n => by simp [w,r,v,hp]
  have hMLim : Tendsto (fun n => ∫ p, ‖w n p‖ ^ 2 ∂μ) atTop (𝓝 m) := by
    change Tendsto (fun n => ∫ p, ‖w n p‖ ^ 2 ∂μ) atTop (𝓝 (∫ p, ‖v p‖ ^ 2 ∂μ))
    apply tendsto_integral_of_dominated_convergence (fun p => ‖v p‖ ^ 2)
      (fun n => (hw n).2.aestronglyMeasurable.norm.pow 2)
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
    · intro n
      apply ae_of_all
      intro p
      change ‖‖w n p‖ ^ 2‖ ≤ ‖v p‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hwB n p).2.2 2
    · exact ae_of_all _ fun p => tendsto_const_nhds.congr'
        ((hEventually p).mono fun n hn => by simp [hn])
  let η₁ (n : ℕ) : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (η n)) UpperHalfPlane.upperHalfPlaneSet :=
    (hη n).1.1.of_le (by simp)
  let err (n : ℕ) := ∫ p, complexSurfaceGradientDensity Γ (η n) (η₁ n) p * ‖u p‖ ^ 2 ∂μ
  have hErr : Tendsto err atTop (𝓝 0) := actual_nodal_cutoff_weighted_energy_tendsto_zero Γ
    u hu.1 huReal hGrad χ C (fun n => (hχ n).2.2.1.of_le (by simp)) (fun n => (hχ n).2.1)
    (fun n => (hχ n).2.2.2.1) x η₁ (fun n => (hη n).2)
  have hEq (n : ℕ) : (∫ p, complexSurfaceGradientDensity Γ (w n)
      ((hw n).1.of_le (by simp)) p ∂μ) = lam * (∫ p, ‖w n p‖ ^ 2 ∂μ) + err n := by
    have h := actual_eigenfunction_compact_cutoff_rayleigh Γ lam u hu (r n) (hrSmooth n) (hrK n)
    have hGradEq := actual_gradient_density_congr Γ (hEtaEq n)
      ((hrSmooth n).of_le (by simp)) (η₁ n)
    change (∫ p, complexSurfaceGradientDensity Γ (w n) ((hw n).1.of_le (by simp)) p ∂μ) =
      lam * (∫ p, ‖w n p‖ ^ 2 ∂μ) +
      ∫ p, complexSurfaceGradientDensity Γ (fun q => (r n q : ℂ))
        ((hrSmooth n).of_le (by simp)) p * ‖u p‖ ^ 2 ∂μ at h
    rwa [hGradEq] at h
  refine ⟨hMass,w,hw,hwSupport,hwB,hEventually,hMLim,?_⟩
  have hSum : Tendsto (fun n => lam * (∫ p, ‖w n p‖ ^ 2 ∂μ) + err n) atTop
      (𝓝 (lam * m)) := by simpa only [add_zero] using (hMLim.const_mul lam).add hErr
  exact hSum.congr' (Eventually.of_forall fun n => (hEq n).symm)

end WP.V5.Spectral.Classical
