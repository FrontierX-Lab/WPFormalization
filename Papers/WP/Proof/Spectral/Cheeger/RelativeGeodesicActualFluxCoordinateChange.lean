import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicIntegratedPoincareFlux
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPoincareFluxFrameInvariance
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalLogHeightChart
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The original ambient flux is a one-form in the actual charts.
Its deck covariance and compact physical support are obtained directly
from the exact ambient lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Function MeasureTheory Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

/-- Pulling a coordinate area coefficient through any two-dimensional
linear map multiplies it by the ordinary oriented Jacobian. -/
theorem poincare_pullback_density_linear_directions
    (x y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    poincarePullbackDensity x y (D (1,0)) (D (0,1)) p =
      D.det * poincarePullbackDensity x y (1,0) (0,1) p := by
  let M := (fderiv ℝ x p).prod (fderiv ℝ y p)
  have h := LinearMap.det_comp M.toLinearMap D.toLinearMap
  change (M.comp D).det = M.det * D.det at h
  rw [original_realPair_det (M.comp D),original_realPair_det M] at h
  change (fderiv ℝ x p (D (1,0)) * fderiv ℝ y p (D (0,1)) -
    fderiv ℝ x p (D (0,1)) * fderiv ℝ y p (D (1,0))) = _ at h
  unfold poincarePullbackDensity
  rw [h,← mul_div_assoc]
  congr 1
  exact mul_comm _ _

/-- The physical area density in the original log-height plane. -/
def originalLogHeightAreaDensity (p : ℝ × ℝ) : ℝ :=
  poincarePullbackDensity (fun q => (originalLogHeightChart.symm q).re)
    (fun q => (originalLogHeightChart.symm q).im) (1,0) (0,1) p

theorem originalLogHeightAreaDensity_eq_exp (p : ℝ × ℝ) :
    originalLogHeightAreaDensity p = Real.exp (-p.2) := by
  have hExp := (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  change HasFDerivAt (fun q : ℝ × ℝ => Real.exp q.2) _ p at hExp
  change poincarePullbackDensity Prod.fst (fun q : ℝ × ℝ => Real.exp q.2) (1,0) (0,1) p = _
  rw [poincarePullbackDensity,hasFDerivAt_fst.fderiv,hExp.fderiv,Real.exp_neg]
  simp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    smul_apply,smul_eq_mul,one_mul,mul_one,zero_mul,sub_zero]
  field_simp [Real.exp_ne_zero]

/-- The original area density transforms by the exact oriented
Jacobian on a special-linear overlap. -/
theorem originalLogHeightAreaDensity_frame (P : SL(2, ℝ)) (p : ℝ × ℝ) :
    (fderiv ℝ (originalLogHeightFrame P) p).det * originalLogHeightAreaDensity (originalLogHeightFrame P p) =
      originalLogHeightAreaDensity p := by
  let Q := originalLogHeightChart.symm
  let e := originalLogHeightFrame P
  let x (p : ℝ × ℝ) := (Q p).re
  let y (p : ℝ × ℝ) := (Q p).im
  have hQ := (contDiff_originalLogHeightChart_symm_complex (k := ∞)).differentiable (by simp)
  have hx : DifferentiableAt ℝ x (e p) := (Complex.reCLM.hasFDerivAt.comp _ (hQ (e p)).hasFDerivAt).differentiableAt
  have hy : DifferentiableAt ℝ y (e p) := (Complex.imCLM.hasFDerivAt.comp _ (hQ (e p)).hasFDerivAt).differentiableAt
  have hEq (w : ℝ × ℝ) : Q (e w) = P • Q w := originalLogHeightChart.symm_apply_apply _
  change _ * poincarePullbackDensity x y (1,0) (0,1) (e p) = poincarePullbackDensity x y (1,0) (0,1) p
  rw [← poincare_pullback_density_linear_directions,
    ← poincare_pullback_density_comp x y e p (1,0) (0,1) hx hy
      ((contDiff_originalLogHeightFrame P).differentiable (by simp) p)]
  have hxEq : x ∘ e = fun w => (P • Q w).re := funext fun w => congrArg UpperHalfPlane.re (hEq w)
  have hyEq : y ∘ e = fun w => (P • Q w).im := funext fun w => congrArg UpperHalfPlane.im (hEq w)
  rw [hxEq,hyEq]
  exact poincare_pullback_density_smul_eq P Q p (1,0) (0,1) (hQ p)

/-- In a stationary original column there is no time component of the
Poincaré flux. -/
theorem integrated_poincare_flux_eq_zero_of_stationary
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (p v : ℝ × ℝ) (hX : ∀ t, x (t,p) = x (0,p)) (hY : ∀ t, y (t,p) = y (0,p)) :
    integratedPoincareFlux x y v p = 0 := by
  have hT (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Differentiable ℝ f)
      (h0 : ∀ t, f (t,p) = f (0,p)) (t : ℝ) : fderiv ℝ f (t,p) (1,0) = 0 := by
    have hDerivative : HasDerivAt (fun s : ℝ => f (s,p)) (fderiv ℝ f (t,p) (1,0)) t :=
      (hf (t,p)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
    have hEq : (fun s : ℝ => f (s,p)) = fun _ => f (0,p) := funext h0
    rw [hEq] at hDerivative
    exact hDerivative.deriv.symm.trans (deriv_const t _)
  have hZero (t : ℝ) : poincarePullbackDensity x y (1,0) (0,v) (t,p) = 0 := by
    simp only [poincarePullbackDensity,hT x hx hX t,hT y hy hY t,zero_mul,mul_zero,sub_self,zero_div]
  simp only [integratedPoincareFlux,hZero,intervalIntegral.integral_zero]

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual deck action carries the integrated flux as an oriented
one-form. The base tangent is pushed forward by the original deck chart. -/
theorem integrated_poincare_flux_actual_deck_covariance
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hDeck : ∀ (a : Γ) t z, L (t,originalLogHeightChart (a • z)) =
      a • L (t,originalLogHeightChart z))
    (a : Γ) (p v : ℝ × ℝ) :
    let M := originalLogHeightFrame (a : SL(2, ℝ))
    let x (z : ℝ × (ℝ × ℝ)) := (L z).re
    let y (z : ℝ × (ℝ × ℝ)) := (L z).im
    integratedPoincareFlux x y (fderiv ℝ M p v) (M p) =
      integratedPoincareFlux x y v p := by
  let M := originalLogHeightFrame (a : SL(2, ℝ))
  let H (q : ℝ × (ℝ × ℝ)) := (q.1,M q.2)
  let x (z : ℝ × (ℝ × ℝ)) := (L z).re
  let y (z : ℝ × (ℝ × ℝ)) := (L z).im
  have hM := (contDiff_originalLogHeightFrame (a : SL(2, ℝ))).differentiable (by simp)
  have hx : Differentiable ℝ x := (Complex.reCLM.contDiff.comp hL).differentiable (by simp)
  have hy : Differentiable ℝ y := (Complex.imCLM.contDiff.comp hL).differentiable (by simp)
  have hMDeck (t : ℝ) (w : ℝ × ℝ) : L (H (t,w)) = a • L (t,w) := by
    have h := hDeck a t (originalLogHeightChart.symm w)
    rw [originalLogHeightChart.apply_symm_apply] at h
    exact h
  have hRe : x ∘ H = fun q => ((a : SL(2, ℝ)) • L q).re :=
    funext fun q => congrArg UpperHalfPlane.re (hMDeck q.1 q.2)
  have hIm : y ∘ H = fun q => ((a : SL(2, ℝ)) • L q).im :=
    funext fun q => congrArg UpperHalfPlane.im (hMDeck q.1 q.2)
  unfold integratedPoincareFlux
  apply intervalIntegral.integral_congr
  intro t _
  have hSecond : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => M q.2)
      ((fderiv ℝ M p).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (t,p) := by
    change HasFDerivAt (M ∘ Prod.snd) _ (t,p)
    exact (hM p).hasFDerivAt.comp (t,p) (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,p)))
  have hH := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,p))).prodMk hSecond
  change HasFDerivAt H _ (t,p) at hH
  have hT : fderiv ℝ H (t,p) (1,0) = (1,0) := by
    rw [hH.fderiv]
    change (1,fderiv ℝ M p 0) = (1,0)
    rw [map_zero]
  have hS : fderiv ℝ H (t,p) (0,v) = (0,fderiv ℝ M p v) := by rw [hH.fderiv]; rfl
  have hNatural := poincare_pullback_density_comp x y H (t,p) (1,0) (0,v)
    (hx (H (t,p))) (hy (H (t,p))) hH.differentiableAt
  rw [hT,hS,hRe,hIm] at hNatural
  exact hNatural.symm.trans
    (poincare_pullback_density_smul_eq (a : SL(2, ℝ)) L (t,p) (1,0) (0,v)
      (hL.differentiable (by simp) (t,p)))

end WP.Spectral.RelativeGeodesic
