import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.ActualQuotientGradient
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompactChartLaplacianProduct

/-! A smooth genuine end multiplier may have infinite support. Its
differential graph bounds only use the compact physical transition. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.MarkedQuotientTransport

private theorem actual_end_cutoff_lift_locally_constant
    (Γ : Subgroup SL(2,ℝ)) (u : OrbitSurface Γ → ℝ) (z : ℍ) (a : ℝ)
    (h : u =ᶠ[𝓝 (OrbitSurface.projection Γ z)] fun _ => a) :
    ActualPDE.zeroExtendedLift Γ (fun q => (u q : ℂ)) =ᶠ[𝓝 (z : ℂ)] fun _ => (a : ℂ) := by
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq]
  change ∀ᶠ w : ℍ in 𝓝 z, ActualPDE.zeroExtendedLift Γ (fun q => (u q : ℂ)) w = (a : ℂ)
  have hA := h.comp_tendsto (OrbitSurface.continuous_projection Γ).continuousAt
  filter_upwards [hA] with w hw
  have hX : 0 < (w : ℂ).im := w.im_pos
  rw [ActualPDE.zeroExtendedLift,dite_eq_left hX]
  exact_mod_cast hw

set_option maxHeartbeats 950000 in
/-- Bounded original hyperbolic first and second cutoff coefficients
follow from the original compact transition and the deck invariance
of the actual gradient and Laplacian. -/
theorem actual_end_cutoff_derivative_bounds
    (Γ : Subgroup SL(2,ℝ)) (u : OrbitSurface Γ → ℝ)
    (hu : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (u q : ℂ)))
      ActualPDE.upperHalfPlaneSet)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K)
    (hLoc : ∀ q ∉ K, ∃ a : ℝ, u =ᶠ[𝓝 q] fun _ => a) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧
      (∀ z : ℍ, ‖ActualPDE.positiveHyperbolicExpression Γ (fun q => (u q : ℂ)) z‖ ≤ L) ∧
      (∀ z : ℍ, z.im * ‖chartDirectionalDerivative 1
        (ActualPDE.zeroExtendedLift Γ (fun q => (u q : ℂ))) (z : ℂ)‖ ≤ D) ∧
      ∀ z : ℍ, z.im * ‖chartDirectionalDerivative Complex.I
        (ActualPDE.zeroExtendedLift Γ (fun q => (u q : ℂ))) (z : ℂ)‖ ≤ D := by
  let π := OrbitSurface.projection Γ
  let w (q : OrbitSurface Γ) := (u q : ℂ)
  let F := ActualPDE.zeroExtendedLift Γ w
  let F₀ := realComplexLift Γ u
  have hF₀ : ContDiffOn ℝ 1 F₀ ActualPDE.upperHalfPlaneSet :=
    (Complex.reCLM.contDiff.comp_contDiffOn (hu.of_le (by simp)))
  have hRep : F = Complex.ofRealCLM ∘ F₀ := by
    funext z
    by_cases hz : 0 < z.im
    · simp only [F,F₀,w,realComplexLift,ActualPDE.zeroExtendedLift,dite_eq_left hz,
        Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_re]
    · simp only [F,F₀,w,realComplexLift,ActualPDE.zeroExtendedLift,dite_eq_right hz,
        Function.comp_apply,Complex.ofRealCLM_apply,Complex.zero_re,Complex.ofReal_zero]
  let Δ : OrbitSurface Γ → ℂ := Quotient.lift
    (ActualPDE.positiveHyperbolicExpression Γ w) (by
      intro a b hab
      obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ a b).mp (Quotient.sound hab)
      exact (hg ▸ actual_positive_expression_invariant Γ w hu g a).symm)
  let E := surfaceGradientDensity Γ u hF₀
  have hΔ : Continuous Δ := (OrbitSurface.continuous_iff Γ Δ).mpr
    (actual_positive_expression_continuous Γ w hu)
  have hE : Continuous E := continuous_surfaceGradientDensity Γ u hF₀
  obtain ⟨L,hL⟩ := (hK.image hΔ.norm).bddAbove
  obtain ⟨D,hD⟩ := (hK.image hE).bddAbove
  let M := Real.sqrt (max 0 D)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hLoc' (z : ℍ) (hz : π z ∉ K) : ∃ a : ℝ, F =ᶠ[𝓝 (z : ℂ)] fun _ => (a : ℂ) := by
    obtain ⟨a,ha⟩ := hLoc (π z) hz
    exact ⟨a,actual_end_cutoff_lift_locally_constant Γ u z a ha⟩
  have hGradient (z : ℍ) :
      (z.im * ‖chartDirectionalDerivative 1 F (z : ℂ)‖)^2 +
        (z.im * ‖chartDirectionalDerivative Complex.I F (z : ℂ)‖)^2 ≤ max 0 D := by
    unfold chartDirectionalDerivative
    by_cases hz : π z ∈ K
    · have h₀ : DifferentiableAt ℝ F₀ (z : ℂ) :=
        ((hF₀.differentiableOn (by norm_num)).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))
      have hDer : fderiv ℝ F (z : ℂ) = Complex.ofRealCLM.comp (fderiv ℝ F₀ (z : ℂ)) := by
        rw [hRep]
        exact (Complex.ofRealCLM.hasFDerivAt.comp _ h₀.hasFDerivAt).fderiv
      have hDen : E (π z) = complexGradientDensity F₀ z :=
        surfaceGradientDensity_projection Γ u hF₀ z
      have hE' := (hD ⟨π z,hz,rfl⟩).trans (le_max_right 0 D)
      rw [hDen] at hE'
      simp only [hDer,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real,
        Real.norm_eq_abs,mul_pow,sq_abs]
      simpa only [complexGradientDensity,mul_add] using hE'
    · obtain ⟨b,hb⟩ := hLoc' z hz
      have hDer : fderiv ℝ F (z : ℂ) = 0 := hb.fderiv_eq (𝕜 := ℝ) |>.trans (fderiv_const_apply _)
      simp only [hDer,ContinuousLinearMap.zero_apply,norm_zero,mul_zero,zero_pow (by decide :
        (2 : ℕ) ≠ 0),zero_add,le_max_left]
  refine ⟨max 0 L,M,le_max_left _ _,hM,?_,?_,?_⟩
  · intro z
    by_cases hz : π z ∈ K
    · exact (hL ⟨π z,hz,rfl⟩).trans (le_max_right _ _)
    · obtain ⟨a,ha⟩ := hLoc' z hz
      have hEq := (InnerProductSpace.laplacian_congr_nhds ha).eq_of_nhds
      change ‖-((z.im^2 : ℝ) : ℂ) * Laplacian.laplacian F (z : ℂ)‖ ≤ _
      rw [hEq,InnerProductSpace.laplacian_const,Pi.zero_apply,mul_zero,norm_zero]
      exact le_max_left _ _
  · intro z
    apply (sq_le_sq₀ (mul_nonneg z.im_pos.le (norm_nonneg _)) hM).mp
    rw [Real.sq_sqrt (le_max_left _ _)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hGradient z)
  · intro z
    apply (sq_le_sq₀ (mul_nonneg z.im_pos.le (norm_nonneg _)) hM).mp
    rw [Real.sq_sqrt (le_max_left _ _)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hGradient z)

end WP.V5.Spectral.SchulzeExact
