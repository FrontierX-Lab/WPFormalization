import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! The Poincaré area sweep of a genuine cylindrical parameter rectangle
is its two endpoint integrals. Affine upper-half-plane deck seams cancel. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Set
open scoped Interval

namespace WP.Spectral.RelativeGeodesic

private theorem derivative_partial_div {x y : ℝ × ℝ → ℝ} (hx : ContDiff ℝ 2 x)
    (hy : ContDiff ℝ 2 y) (p v w : ℝ × ℝ) (hPos : y p ≠ 0) :
    fderiv ℝ (fun q => fderiv ℝ x q w / y q) p v =
      (fderiv ℝ (fderiv ℝ x) p v w * y p - fderiv ℝ x p w * fderiv ℝ y p v) / y p ^ 2 := by
  let K := fderiv ℝ x
  have hK : ContDiff ℝ 1 K := hx.fderiv_right (m := 1) (by norm_num)
  let n (q : ℝ × ℝ) := K q w
  have hn : ContDiff ℝ 1 n := hK.clm_apply contDiff_const
  have hDiv : DifferentiableAt ℝ (fun q => n q / y q) p :=
    ((hn.contDiffAt.div (hy.of_le (by norm_num)).contDiffAt hPos).differentiableAt one_ne_zero)
  let line (a : ℝ) := p + a • v
  have hl : HasDerivAt line v 0 := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have hp : line 0 = p := by simp [line]
  have h₁ : HasDerivAt (fun a => n (line a)) (fderiv ℝ K p v w) 0 := by
    have h := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p
      ((hK.differentiable one_ne_zero p).hasFDerivAt)
    have h' : HasFDerivAt n ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ K p)) (line 0) := hp.symm ▸ h
    simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply] using
      h'.comp_hasDerivAt 0 hl
  have h₂ : HasDerivAt (fun a => y (line a)) (fderiv ℝ y p v) 0 := by
    have h : HasFDerivAt y (fderiv ℝ y p) (line 0) := hp.symm ▸
      (hy.differentiable (by norm_num) p).hasFDerivAt
    exact h.comp_hasDerivAt 0 hl
  have h₃ : HasDerivAt (fun a => n (line a) / y (line a))
      (fderiv ℝ (fun q => n q / y q) p v) 0 := by
    have h : HasFDerivAt (fun q => n q / y q) (fderiv ℝ (fun q => n q / y q) p) (line 0) :=
      hp.symm ▸ hDiv.hasFDerivAt
    exact h.comp_hasDerivAt 0 hl
  have he := h₃.unique (h₁.div h₂ (by rw [hp]; exact hPos))
  simpa only [hp] using he

private theorem derivative_horizontal_trace {x : ℝ × ℝ → ℝ} (hx : Differentiable ℝ x) (t s : ℝ) :
    HasDerivAt (fun a => x (a,s)) (fderiv ℝ x (t,s) (1,0)) t := by
  simpa only [Function.comp_def,id_eq] using
    (hx (t,s)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))

/-- Stokes for the actual upper-half-plane area form pulled back to the
parameter square. The two vertical seams cancel under the same positive
horizontal dilation and translation. -/
theorem poincare_rectangle_stokes_of_affine_seam
    (x y : ℝ × ℝ → ℝ) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hPos : ∀ p, 0 < y p) (scale shift : ℝ) (hScale : 0 < scale)
    (hSeamX : ∀ t : ℝ, x (t,1) = scale * x (t,0) + shift)
    (hSeamY : ∀ t : ℝ, y (t,1) = scale * y (t,0)) :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      (fderiv ℝ x (t,s) (1,0) * fderiv ℝ y (t,s) (0,1) -
        fderiv ℝ x (t,s) (0,1) * fderiv ℝ y (t,s) (1,0)) / y (t,s)^2) =
      (∫ s in (0 : ℝ)..1, fderiv ℝ x (1,s) (0,1) / y (1,s)) -
        (∫ s in (0 : ℝ)..1, fderiv ℝ x (0,s) (0,1) / y (0,s)) := by
  let F (p : ℝ × ℝ) := fderiv ℝ x p (0,1) / y p
  let G (p : ℝ × ℝ) := -(fderiv ℝ x p (1,0) / y p)
  have hF : ContDiff ℝ 1 F :=
    ((hx.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).div
      (hy.of_le (by norm_num)) (fun p => (hPos p).ne')
  have hG : ContDiff ℝ 1 G :=
    (((hx.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).div
      (hy.of_le (by norm_num)) (fun p => (hPos p).ne')).neg
  have hDensity (p : ℝ × ℝ) : fderiv ℝ F p (1,0) + fderiv ℝ G p (0,1) =
      (fderiv ℝ x p (1,0) * fderiv ℝ y p (0,1) -
        fderiv ℝ x p (0,1) * fderiv ℝ y p (1,0)) / y p ^ 2 := by
    dsimp only [F,G]
    have hNeg : (fun q : ℝ × ℝ => -((fderiv ℝ x q) (1,0) / y q)) =
        -(fun q : ℝ × ℝ => (fderiv ℝ x q) (1,0) / y q) := rfl
    rw [hNeg,fderiv_neg,neg_apply,derivative_partial_div hx hy p (1,0) (0,1) (hPos p).ne',
      derivative_partial_div hx hy p (0,1) (1,0) (hPos p).ne']
    rw [(hx.contDiffAt.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq (1,0) (0,1)]
    ring
  have hInt : IntegrableOn (fun p => fderiv ℝ F p (1,0) + fderiv ℝ G p (0,1))
      (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) :=
    (((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).add
      ((hG.continuous_fderiv (by norm_num)).clm_apply continuous_const)).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)
  have hStokes := integral2_divergence_prod_of_hasFDerivAt F G (fderiv ℝ F) (fderiv ℝ G) 0 0 1 1
    hF.continuous.continuousOn hG.continuous.continuousOn
    (fun p _ => (hF.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _ => (hG.differentiable one_ne_zero p).hasFDerivAt) hInt
  have hCancel (t : ℝ) : G (t,1) = G (t,0) := by
    have hDX (s : ℝ) := derivative_horizontal_trace (hx.differentiable (by norm_num)) t s
    have hMotion := ((hDX 0).const_mul scale).const_add shift
    have hMove : HasDerivAt (fun a => x (a,1)) (scale * fderiv ℝ x (t,0) (1,0)) t := by
      convert hMotion using 1
      exact funext (fun a => (hSeamX a).trans (add_comm _ _))
    have hDeriv := (hDX 1).unique hMove
    dsimp only [G]
    rw [hDeriv,hSeamY,mul_div_mul_left _ _ hScale.ne']
  have hCancelled : (∫ t in (0 : ℝ)..1, G (t,1)) = (∫ t in (0 : ℝ)..1, G (t,0)) :=
    intervalIntegral.integral_congr (fun t _ => hCancel t)
  rw [hCancelled,sub_self,zero_add] at hStokes
  simp_rw [hDensity] at hStokes
  exact hStokes

end WP.Spectral.RelativeGeodesic
