import Papers.WP.Proof.Spectral.Funnel.Energy.FermiLaplacian
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingRadialExpression
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Differential expression of the actual positive-waist quotient in the
fixed area coordinate near the opening cylinder. -/

noncomputable section
set_option autoImplicit false

open Function
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar WP.V5.Spectral.FunnelModes

private theorem radial_deriv (f : ℝ × ℝ → ℂ) (hf : Differentiable ℝ f) (a t : ℝ) :
    deriv (fun x => f (x,t)) a = radialPartial f (a,t) := by
  exact ((hf (a,t)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a t))).deriv

private theorem angular_deriv (f : ℝ × ℝ → ℂ) (hf : Differentiable ℝ f) (a t : ℝ) :
    deriv (fun x => f (a,x)) t = angularPartial f (a,t) := by
  exact ((hf (a,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))).deriv

private theorem radial_deriv_two (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a t : ℝ) :
    deriv (deriv (fun x => f (x,t))) a = radialPartial (radialPartial f) (a,t) := by
  have hFirst : deriv (fun x => f (x,t)) = fun x => radialPartial f (x,t) :=
    funext fun x => radial_deriv f (hf.differentiable (by simp)) x t
  rw [hFirst]
  have hD : ContDiff ℝ (⊤ : ℕ∞) (radialPartial f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact radial_deriv _ (hD.differentiable (by simp)) a t

private theorem angular_deriv_two (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a t : ℝ) :
    deriv (deriv (fun x => f (a,x))) t = angularPartial (angularPartial f) (a,t) := by
  have hFirst : deriv (fun x => f (a,x)) = fun x => angularPartial f (a,x) :=
    funext fun x => angular_deriv f (hf.differentiable (by simp)) a x
  rw [hFirst]
  have hD : ContDiff ℝ (⊤ : ℕ∞) (angularPartial f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact angular_deriv _ (hD.differentiable (by simp)) a t

/-- The original quotient Laplacian in the period-one area coordinate,
with reciprocal angular coefficient and the exact divergence radial part. -/
theorem actual_pinching_fermi_expression (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (A : SL(2,ℝ)) (ell : ℝ) (hell : 0 < ell) (r t : ℝ) :
    let v := complexConjugatedFermiPullback Γ u A ell
    let f (p : ℝ × ℝ) := v (Real.arsinh (p.1 / ell),p.2)
    let a := ell * Real.sinh r
    ActualPDE.positiveHyperbolicExpression Γ u (A • fermiPoint r (ell * t)) =
      -((ell ^ 2 + a ^ 2) • radialPartial (radialPartial f) (a,t) +
        (2 * a) • radialPartial f (a,t) +
        (ell ^ 2 + a ^ 2)⁻¹ • angularPartial (angularPartial f) (a,t)) := by
  let v := complexConjugatedFermiPullback Γ u A ell
  let f (p : ℝ × ℝ) := v (Real.arsinh (p.1 / ell),p.2)
  let a (x : ℝ) := ell * Real.sinh x
  obtain ⟨hV,hLap⟩ := actual_fermi_laplacian_expression Γ u hu A ell hell
  change ContDiff ℝ (⊤ : ℕ∞) v at hV
  have hF : ContDiff ℝ (⊤ : ℕ∞) f := by
    have hRad : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.arsinh (p.1 / ell)) :=
      Real.contDiff_arsinh.comp
        ((contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : ℝ × ℝ → ℝ)).div_const ell)
    exact hV.comp (hRad.prodMk contDiff_snd)
  have hCoordinate (x : ℝ) : Real.arsinh (a x / ell) = x := by
    dsimp only [a]
    rw [mul_div_cancel_left₀ _ hell.ne',Real.arsinh_sinh]
  have hRad : (fun x => v (x,t)) = (fun x => f (x,t)) ∘ a := by
    funext x
    simp only [Function.comp_apply,f,hCoordinate]
  have hRadC : ContDiff ℝ 2 (fun x => f (x,t)) :=
    (hF.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hRadOp := pinching_radial_expression ell r (fun x => f (x,t)) hRadC
  change deriv (deriv ((fun x => f (x,t)) ∘ a)) r +
    (Real.sinh r / Real.cosh r) • deriv ((fun x => f (x,t)) ∘ a) r = _ at hRadOp
  rw [← hRad,radial_deriv_two _ hV,radial_deriv _ (hV.differentiable (by simp)),
    radial_deriv_two _ hF,radial_deriv _ (hF.differentiable (by simp))] at hRadOp
  have hAng : (fun y => v (r,y)) = fun y => f (a r,y) := by
    funext y
    simp only [f,hCoordinate]
  have hAngOp : angularPartial (angularPartial v) (r,t) = angularPartial (angularPartial f) (a r,t) := by
    rw [← angular_deriv_two _ hV,← angular_deriv_two _ hF,hAng]
  have hCoeff : (ell * Real.cosh r) ^ 2 = ell ^ 2 + a r ^ 2 := by
    have hC : Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 :=
      by linarith only [Real.cosh_sq_sub_sinh_sq r]
    rw [mul_pow,hC]
    dsimp only [a]
    ring
  change ActualPDE.positiveHyperbolicExpression Γ u (A • fermiPoint r (ell * t)) =
    -((ell ^ 2 + a r ^ 2) • radialPartial (radialPartial f) (a r,t) +
      (2 * a r) • radialPartial f (a r,t) +
      (ell ^ 2 + a r ^ 2)⁻¹ • angularPartial (angularPartial f) (a r,t))
  rw [hLap r t,hRadOp,hCoeff,hAngOp]

end WP.V5.Spectral.SchulzeExact
