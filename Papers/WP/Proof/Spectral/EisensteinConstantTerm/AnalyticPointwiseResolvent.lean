import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticCuspResolventFamily
import Papers.WP.Proof.Spectral.ActualLaplacian.ContinuousGraphEvaluation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! The actual smooth normalized waves can be evaluated analytically at each
point because evaluation is bounded on the genuine Laplacian graph. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory
open scoped ContDiff Topology MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

omit [DiscreteTopology Γ] in
theorem original_incoming_cusp_wave_analyticAt {T : ℝ} (hT : C.height j < T)
    (p : ActualPDE.Surface Γ) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => originalIncomingCuspWave Γ C j s T p) s₀ := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  by_cases h : ∃ q : CuspCosets Γ C j, C.height j < cuspCosetHeight Γ C j q z
  · obtain ⟨q,hq⟩ := h
    let y := cuspCosetHeight Γ C j q z
    have hy : 0 < y := (C.height_pos j).trans hq
    have heq : (fun s : ℂ => originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z)) =
        (fun s : ℂ => (Real.smoothTransition (y-T) : ℂ)*Complex.exp (Complex.log (y : ℂ)*s)) := by
      funext s
      rw [originalIncomingCuspWave,cuspProfile_projection,cuspProfileUpstairs,
        tsum_eq_single q (fun r hr => incomingCuspRadialProfile_zero s
          ((le_of_not_gt fun hs => hr (deep_cuspCosetHeight_unique Γ C j hs hq)).trans hT.le)),
        incomingCuspRadialProfile,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
    rw [heq]
    have hArg : AnalyticAt ℂ (fun s : ℂ => Complex.log (y : ℂ)*s) s₀ := analyticAt_const.mul analyticAt_id
    have hExp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (Complex.log (y : ℂ)*s)) s₀ := by
      simp only [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hArg
    exact analyticAt_const.mul hExp
  · have heq : (fun s : ℂ => originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z)) =
        (fun _ : ℂ => (0 : ℂ)) := by
      funext s
      rw [originalIncomingCuspWave,cuspProfile_projection,cuspProfileUpstairs]
      have hz (q : CuspCosets Γ C j) : incomingCuspRadialProfile s T (cuspCosetHeight Γ C j q z) = 0 :=
        incomingCuspRadialProfile_zero s ((le_of_not_gt fun hq => h ⟨q,hq⟩).trans hT.le)
      simp only [hz,tsum_zero]
    rw [heq]
    exact analyticAt_const

theorem actual_eisenstein_eigenvalue_resolvent
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (s : ℂ)
    (hs : 1/2 < s.re) (hsI : s.im ≠ 0) :
    IsResolventAt (laplacian Γ hG) (s*(1-s)) := by
  apply actual_laplacian_has_nonreal_resolvent
  have h : (s*(1-s)).im = (1-2*s.re)*s.im := by
    simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    ring
  rw [h]
  exact mul_ne_zero (by linarith) hsI

/-- Point evaluation of the actual smooth wave is analytic on the original
resolvent domain of the parameter. -/
theorem exists_analytic_actual_pointwise_wave_on_resolvent
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) {T : ℝ} (hT : C.height j < T)
    (p : ActualPDE.Surface Γ) :
    ∃ e : ℂ → ℂ,
      (∀ s, IsResolventAt (laplacian Γ hG) (s*(1-s)) → AnalyticAt ℂ e s) ∧
      ∀ s : ℂ, IsResolventAt (laplacian Γ hG) (s*(1-s)) → ∀ u : ActualPDE.Surface Γ → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet →
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z)) →
        MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ) → e s = u p := by
  obtain ⟨L,hL⟩ := exists_actual_graph_point_evaluation Γ hG hArea p
  let A := laplacian Γ hG
  obtain ⟨ℓ,hℓ,_⟩ := exists_extension_norm_eq A.graph L
  obtain ⟨F,hF,hFae⟩ := exists_entire_actual_cusp_force Γ C j hArea hT
  let eigenvalue (s : ℂ) := s*(1-s)
  let W (s : ℂ) := -(partialResolvent A (eigenvalue s) (F s))
  let X (s : ℂ) : ActualOperator.H Γ × ActualOperator.H Γ := (W s,eigenvalue s • W s-F s)
  let e (s : ℂ) := originalIncomingCuspWave Γ C j s T p + ℓ (X s)
  refine ⟨e,?_,?_⟩
  · intro s hs
    have hW : AnalyticAt ℂ W s := actual_resolvent_remainder_analyticAt Γ hG F s (hF s)
      hs
    have hEigenvalue : AnalyticAt ℂ eigenvalue s := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
    have hX : AnalyticAt ℂ X s := hW.prod ((hEigenvalue.smul hW).sub (hF s))
    exact (original_incoming_cusp_wave_analyticAt Γ C j hT p s).add ((ℓ.analyticAt (X s)).comp (f := X) hX)
  · intro s hs u hu huE huL
    have hS : IsResolventAt A (eigenvalue s) := hs
    obtain ⟨hD,hR⟩ := partialResolvent_right A (eigenvalue s) hS (-F s)
    have hDn : W s ∈ A.domain := by simpa only [map_neg,W] using hD
    have hR' : A ⟨W s,hDn⟩ - eigenvalue s • W s = -F s := by
      simpa only [map_neg,W] using hR
    have hXG : X s ∈ A.graph := by
      refine A.mem_graph_iff.mpr ⟨⟨W s,hDn⟩,rfl,?_⟩
      change A ⟨W s,hDn⟩ = eigenvalue s • W s-F s
      exact (sub_eq_iff_eq_add.mp hR').trans (neg_add_eq_sub _ _)
    let x : A.graph := ⟨X s,hXG⟩
    let b := originalIncomingCuspWave Γ C j s T
    have huw : Continuous (u-b) := (continuous_of_zeroExtendedLift_continuousOn Γ hu.continuousOn).sub
      (continuous_of_zeroExtendedLift_continuousOn Γ (original_incoming_cusp_wave_smooth Γ C j s hT).continuousOn)
    have hW' : huL.toLp (u-b) = W s :=
      actual_resolvent_remainder_eq_of_smooth Γ C j hG hT s hS (F s) (hFae s) u hu huE huL
    have hAE : (u-b) =ᶠ[ae (ActualPDE.surfaceArea Γ)] (W s : ActualPDE.Surface Γ → ℂ) := by
      rw [←hW']
      exact huL.coeFn_toLp.symm
    have hEval : ℓ (X s) = (u-b) p := (hℓ x).trans (hL x (u-b) huw hAE)
    change b p + ℓ (X s) = u p
    rw [hEval,Pi.sub_apply]
    ring

/-- The normalized smooth wave for the true resolvent varies analytically
at every fixed point of the original quotient. -/
theorem exists_analytic_actual_pointwise_resolvent_wave
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) {T : ℝ} (hT : C.height j < T)
    (p : ActualPDE.Surface Γ) :
    ∃ e : ℂ → ℂ,
      (∀ s, 1/2 < s.re → s.im ≠ 0 → AnalyticAt ℂ e s) ∧
      ∀ s : ℂ, 1/2 < s.re → s.im ≠ 0 → ∀ u : ActualPDE.Surface Γ → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet →
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z)) →
        MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ) → e s = u p := by
  obtain ⟨e,hA,hEq⟩ := exists_analytic_actual_pointwise_wave_on_resolvent Γ C j hG hArea hT p
  exact ⟨e, fun s hs hI => hA s (actual_eisenstein_eigenvalue_resolvent Γ hG s hs hI),
    fun s hs hI => hEq s (actual_eisenstein_eigenvalue_resolvent Γ hG s hs hI)⟩

#print axioms original_incoming_cusp_wave_analyticAt
#print axioms exists_analytic_actual_pointwise_resolvent_wave

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
