import Papers.WP.Proof.Geometry.ActualWeakGradient.RealLipschitz
import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient
import Papers.WP.Proof.Geometry.ActualCuspCutoff.HeatOutputBounds

/-! The precise smoothing cutoff of Appendix N.3 has its genuine weak
gradient on the original hyperbolic quotient. The smooth heat output
and its independent heat estimates are inputs, and no new heat operator
is inferred from the desired cutoff conclusion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem smooth_clipped_weak_gradient (α : ℝ) (hα : α < 1/2)
    (u : Plane → ℝ) (hU : ContDiffOn ℝ 1 u upperPlane) :
    let g := smoothingClamp α ∘ u
    WeakGradientOn upperPlane (fun p => (g p : ℂ))
      (fun p => ((lineDeriv ℝ g p (1,0) : ℝ) : ℂ))
      (fun p => ((lineDeriv ℝ g p (0,1) : ℝ) : ℂ)) := by
  apply weakGradientOn_of_compact_neighborhood
  intro S hS hsub
  by_cases hne : S.Nonempty
  · obtain ⟨p,hp,hle⟩ := hS.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨R,hR⟩ := hS.bddAbove_image (continuous_norm.continuousOn)
    let a := p.2/2
    have hp₂ : 0 < p.2 := hsub hp
    have ha : 0 < a := half_pos hp₂
    let K := Metric.closedBall (0 : Plane) (R+1) ∩ {q | a ≤ q.2}
    let V := Metric.ball (0 : Plane) (R+1) ∩ {q | a < q.2}
    have hK : IsCompact K :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)
    have hconv : Convex ℝ K := (convex_closedBall _ _).inter
      (convex_halfSpace_ge (ContinuousLinearMap.snd ℝ ℝ ℝ).isLinear a)
    have hKsub : K ⊆ upperPlane := fun q hq => ha.trans_le hq.2
    have hV : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_snd)
    have hVsub : V ⊆ K := fun _ hq => ⟨Metric.ball_subset_closedBall hq.1,le_of_lt (show a < _ from hq.2)⟩
    have hSV : S ⊆ V := by
      intro q hq
      refine ⟨?_,(half_lt_self hp₂).trans_le (hle hq)⟩
      have hmax : ‖q‖ ≤ R := hR ⟨q,hq,rfl⟩
      simpa only [Metric.mem_ball,dist_zero_right] using hmax.trans_lt (lt_add_one R)
    obtain ⟨D,hD⟩ := (hU.mono hKsub).exists_lipschitzOnWith one_ne_zero hconv hK
    exact ⟨V,hV,hSV,weakGradientOn_real_lipschitz hV
      ((smoothing_clamp_lipschitz α hα).comp_lipschitzOnWith (hD.mono hVsub))⟩
  · exact ⟨∅,isOpen_empty,(not_nonempty_iff_eq_empty.mp hne).le,
      weakGradientOn_real_lipschitz isOpen_empty
        (LipschitzOnWith.of_dist_le_mul (K:=0) (by simp))⟩

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Real form of the SAME old-quotient lift used for the original weak
form domain, extended by zero on the unused complement. -/
def originalRealLift (u : OrbitSurface Γ → ℝ) (p : Plane) : ℝ :=
  if hp : 0 < p.2 then u (OrbitSurface.projection Γ ⟨⟨p.1,p.2⟩,hp⟩) else 0

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem clipped_original_lift (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2)
    (u : OrbitSurface Γ → ℝ) :
    planeLift Γ (fun q => (smoothingClamp α (u q) : ℂ)) =
      fun p => ((smoothingClamp α (originalRealLift Γ u p) : ℝ) : ℂ) := by
  funext p
  unfold planeLift ActualPDE.zeroExtendedLift originalRealLift
  by_cases hp : 0 < p.2
  · simp [hp]
  · simp [hp,smoothing_clamp_zero hα hα₀.le]

/-- The exact cutoff on the ORIGINAL hyperbolic surface has the
original distributional derivatives and the literal (N.2) truncation
energy factor. No unproved smoothing step is absorbed into the weak
form domain of a different surface. -/
theorem smoothed_original_cutoff_weak_energy (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2)
    (u : OrbitSurface Γ → ℝ) (hU : ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane) :
    let g := smoothingClamp α ∘ originalRealLift Γ u
    let gx (p : Plane) := ((lineDeriv ℝ g p (1,0) : ℝ) : ℂ)
    let gy (p : Plane) := ((lineDeriv ℝ g p (0,1) : ℝ) : ℂ)
    let ux (p : Plane) := ((lineDeriv ℝ (originalRealLift Γ u) p (1,0) : ℝ) : ℂ)
    let uy (p : Plane) := ((lineDeriv ℝ (originalRealLift Γ u) p (0,1) : ℝ) : ℂ)
    IsWeakGradient Γ (fun q => (smoothingClamp α (u q) : ℂ)) gx gy ∧
      gradientEnergy Γ gx gy ≤ ENNReal.ofReal ((1-2*α)⁻¹^2) * gradientEnergy Γ ux uy := by
  constructor
  · unfold IsWeakGradient
    rw [clipped_original_lift Γ α hα₀ hα u]
    exact smooth_clipped_weak_gradient α hα _ hU
  · simp only [gradientEnergy,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    dsimp only
    let p : Plane := (z.re,z.im)
    have hp : p ∈ upperPlane := z.im_pos
    have hD : DifferentiableAt ℝ (originalRealLift Γ u) p :=
      (hU.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hp)
    have hK : 0 ≤ (1-2*α)⁻¹ := inv_nonneg.mpr (by linarith)
    have hSq (v : Plane) :
        (lineDeriv ℝ (smoothingClamp α ∘ originalRealLift Γ u) p v)^2 ≤
        (1-2*α)⁻¹^2*(lineDeriv ℝ (originalRealLift Γ u) p v)^2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK (abs_nonneg _))).mpr
        (smoothing_clamp_lineDeriv_bound α hα _ p v hD)
      simpa only [sq_abs,mul_pow] using h
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ z.im^2 *
          ((1-2*α)⁻¹^2*(lineDeriv ℝ (originalRealLift Γ u) p (1,0))^2+
            (1-2*α)⁻¹^2*(lineDeriv ℝ (originalRealLift Γ u) p (0,1))^2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hSq (1,0)) (hSq (0,1))) (sq_nonneg _)
      _ = _ := by dsimp only [p]; ring

private theorem originalSmooth_weakEnergy_eq (u : OrbitSurface Γ → ℝ)
    (hU : ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane) :
    weakEnergy Γ (fun q => (u q : ℂ)) = gradientEnergy Γ
      (fun p => ((lineDeriv ℝ (originalRealLift Γ u) p (1,0) : ℝ) : ℂ))
      (fun p => ((lineDeriv ℝ (originalRealLift Γ u) p (0,1) : ℝ) : ℂ)) := by
  have hp : planeLift Γ (fun q => (u q : ℂ)) = fun p => (originalRealLift Γ u p : ℂ) := by
    funext p
    unfold planeLift ActualPDE.zeroExtendedLift originalRealLift
    by_cases hz : 0 < p.2 <;> simp [hz]
  have hOpen : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hD : ContDiffOn ℝ 1 (planeLift Γ fun q => (u q : ℂ)) upperPlane := by
    rw [hp]
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hU
  have hG := weakGradientOn_of_C1 hOpen _ hD
  apply (weakEnergy_eq_gradientEnergy Γ hG).trans
  apply setLIntegral_congr_fun
  · exact OrbitSurface.measurable_fundamentalDomain Γ
  · intro z _
    have hAt : DifferentiableAt ℝ (originalRealLift Γ u) (z.re,z.im) :=
      (hU.differentiableOn one_ne_zero).differentiableAt (hOpen.mem_nhds z.im_pos)
    have hd := Complex.ofRealCLM.hasFDerivAt.comp (z.re,z.im) hAt.hasFDerivAt
    have he (v : Plane) : fderiv ℝ (planeLift Γ fun q => (u q : ℂ)) (z.re,z.im) v =
        ((lineDeriv ℝ (originalRealLift Γ u) (z.re,z.im) v : ℝ) : ℂ) := by
      rw [hp,hAt.lineDeriv_eq_fderiv]
      exact congrArg (fun T => T v) hd.fderiv
    simp only [he]

/-- Actual weak-form energy of the literal smoothing clamp, with both
sides evaluated on the same original quotient and measure. -/
theorem smoothed_original_cutoff_form_energy (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2)
    (u : OrbitSurface Γ → ℝ) (hU : ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane) :
    weakEnergy Γ (fun q => (smoothingClamp α (u q) : ℂ)) ≤
      ENNReal.ofReal ((1-2*α)⁻¹^2) * weakEnergy Γ (fun q => (u q : ℂ)) := by
  obtain ⟨hG,hE⟩ := smoothed_original_cutoff_weak_energy Γ α hα₀ hα u hU
  rw [weakEnergy_eq_gradientEnergy Γ hG,originalSmooth_weakEnergy_eq Γ u hU]
  exact hE

end WP.V5.Spectral.PlanarCutoffs
