import Papers.WP.Proof.Geometry.ActualCuspCutoff.OriginalHeatCutoff
import Papers.WP.Proof.Geometry.ActualCuspCutoff.HyperbolicSegment

/-! The physical hyperbolic gradient bound controls the true global
Lipschitz constant on the SAME original complete quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar.ClassicalTargets
open Set
open scoped UpperHalfPlane MatrixGroups

private theorem real_directional_bound (D : Plane →L[ℝ] ℝ) (v : ℂ) :
    |D (v.re,v.im)| ≤ Real.sqrt ((D (1,0))^2+(D (0,1))^2)*‖v‖ := by
  let a := D (1,0)
  let b := D (0,1)
  have hVec : (v.re,v.im) = v.re • ((1,0):Plane) + v.im • ((0,1):Plane) := by
    ext <;> simp
  have hD : D (v.re,v.im) = v.re*a+v.im*b := by
    conv_lhs => rw [hVec]
    simp only [map_add,map_smul,smul_eq_mul,a,b]
  rw [hD]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [sq_nonneg (v.re*b-v.im*a)]

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]

/-- Squared norm of the two true coordinate derivatives in the actual
hyperbolic tensor, for the ORIGINAL real quotient function. -/
def originalGradientNormSq (u : OrbitSurface Γ → ℝ) (z : ℍ) : ℝ :=
  z.im^2*((fderiv ℝ (originalRealLift Γ u) (z.re,z.im) (1,0))^2+
    (fderiv ℝ (originalRealLift Γ u) (z.re,z.im) (0,1))^2)

omit [DiscreteTopology Γ] in
private theorem lift_at_original_quotient (u : OrbitSurface Γ → ℝ) (z : ℍ) :
    originalRealLift Γ u (z.re,z.im) = u (OrbitSurface.projection Γ z) := by
  unfold originalRealLift
  rw [dite_eq_left z.im_pos]
  congr 1

/-- Integrating the computed original gradient bound along minimizing
geodesics gives the exact quantitative global Lipschitz bound. There is
no supplied metric-to-derivative or quotient descent statement. -/
theorem original_lipschitz_of_gradient_bound (u : OrbitSurface Γ → ℝ)
    (hU : ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane) (K : NNReal)
    (hGrad : ∀ z : ℍ, originalGradientNormSq Γ u z ≤ (K:ℝ)^2) :
    LipschitzWith K u := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective Γ q
  obtain ⟨g,hg⟩ := OrbitSurface.exists_dist_projection_eq Γ z w
  let d := dist z (g • w)
  obtain ⟨γ,h0,h1,hC1,_,hSpeed⟩ := smooth_original_hyperbolic_segment z (g • w)
  let β (s : ℝ) : Plane := ((γ s).re,(γ s).im)
  let e := Complex.equivRealProdCLM
  have hβ : ContDiff ℝ 1 β := e.contDiff.comp hC1
  let h := originalRealLift Γ u ∘ β
  have hβp (t : ℝ) : β t ∈ upperPlane := (γ t).im_pos
  have hUdiff (t : ℝ) : DifferentiableAt ℝ (originalRealLift Γ u) (β t) :=
    (hU.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds (hβp t))
  have hDer (t : ℝ) : HasDerivAt h
      ((fderiv ℝ (originalRealLift Γ u) (β t)) (fderiv ℝ β t 1)) t :=
    ((hUdiff t).hasFDerivAt.comp t ((hβ.differentiable one_ne_zero t).hasFDerivAt)).hasDerivAt
  have hBound (t : ℝ) : ‖deriv h t‖ ≤ (K:ℝ)*d := by
    have hparam : fderiv ℝ β t 1 =
        e (fderiv ℝ (fun s => (γ s : ℂ)) t 1) := by
      exact congrArg (fun T => T 1) (e.hasFDerivAt.comp t
        (hC1.differentiable one_ne_zero t).hasFDerivAt).fderiv
    rw [(hDer t).deriv,hparam,Real.norm_eq_abs]
    have hD := real_directional_bound (fderiv ℝ (originalRealLift Γ u) (β t))
      (fderiv ℝ (fun s => (γ s : ℂ)) t 1)
    change |(fderiv ℝ (originalRealLift Γ u) (β t)) _| ≤ _ at hD
    apply hD.trans
    rw [hSpeed]
    have ht : 0 < (γ t).im := (γ t).im_pos
    have hG := hGrad (γ t)
    unfold originalGradientNormSq at hG
    change (γ t).im^2*((fderiv ℝ (originalRealLift Γ u) (β t) (1,0))^2+
      (fderiv ℝ (originalRealLift Γ u) (β t) (0,1))^2) ≤ (K:ℝ)^2 at hG
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) ht.le) K.2).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
    exact hG
  have hEnd := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=1) (C:=(K:ℝ)*d) (f:=h) (f':=deriv h)
    (fun t _ => (hDer t).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun t _ => hBound t) 1 (by norm_num)
  have hValue (t : ℝ) : h t = u (OrbitSurface.projection Γ (γ t)) :=
    lift_at_original_quotient Γ u (γ t)
  rw [hValue,hValue,h0,h1,OrbitSurface.projection_smul,sub_zero,mul_one,Real.norm_eq_abs] at hEnd
  rw [Real.dist_eq,abs_sub_comm,hg]
  exact hEnd

end WP.V5.Spectral.PlanarCutoffs
