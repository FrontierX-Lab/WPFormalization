import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! The Euclidean Laplacian of a compact cutoff of an actual graph test
contains only its Laplacian, its first derivatives and the function. -/

noncomputable section
set_option autoImplicit false

open Set Complex Filter InnerProductSpace
open scoped Topology ContDiff

namespace WP.V5.Spectral.SchulzeExact

def chartDirectionalDerivative (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ f z a

private theorem chart_directional_derivative_contDiffAt (a : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (chartDirectionalDerivative a f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem chart_laplacian_eq_second_directions {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) : Laplacian.laplacian f z =
      chartDirectionalDerivative 1 (chartDirectionalDerivative 1 f) z +
        chartDirectionalDerivative I (chartDirectionalDerivative I f) z := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have h (v : ℂ) : chartDirectionalDerivative v (chartDirectionalDerivative v f) z =
      iteratedFDeriv ℝ 2 f z ![v,v] := by
    let A : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
    have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hEval := A.hasFDerivAt.comp z hD.hasFDerivAt
    change fderiv ℝ (A ∘ fderiv ℝ f) z v = _
    rw [hEval.fderiv,ContinuousLinearMap.comp_apply,iteratedFDeriv_two_apply]
    rfl
  rw [h,h]

private theorem chart_second_directional_derivative_mul (a z : ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hz : z ∈ U) (f g : ℂ → ℂ) (hf : ContDiffOn ℝ 2 f U)
    (hg : ContDiffOn ℝ 2 g U) :
    chartDirectionalDerivative a (chartDirectionalDerivative a (f * g)) z =
      chartDirectionalDerivative a (chartDirectionalDerivative a f) z * g z +
        2 * chartDirectionalDerivative a f z * chartDirectionalDerivative a g z +
        f z * chartDirectionalDerivative a (chartDirectionalDerivative a g) z := by
  let df := chartDirectionalDerivative a f
  let dg := chartDirectionalDerivative a g
  have hFirst : chartDirectionalDerivative a (f * g) =ᶠ[𝓝 z] f * dg + g * df := by
    filter_upwards [hU.mem_nhds hz] with x hx
    have hFx := ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hGx := ((hg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    change fderiv ℝ (fun y => f y * g y) x a = f x * dg x + g x * df x
    rw [fderiv_fun_mul hFx hGx]
    rfl
  have hfz := (hf z hz).contDiffAt (hU.mem_nhds hz)
  have hgz := (hg z hz).contDiffAt (hU.mem_nhds hz)
  have hfD := hfz.differentiableAt (by norm_num)
  have hgD := hgz.differentiableAt (by norm_num)
  have hdfD : DifferentiableAt ℝ df z :=
    (chart_directional_derivative_contDiffAt a hfz).differentiableAt one_ne_zero
  have hdgD : DifferentiableAt ℝ dg z :=
    (chart_directional_derivative_contDiffAt a hgz).differentiableAt one_ne_zero
  change fderiv ℝ (chartDirectionalDerivative a (f * g)) z a = _
  rw [hFirst.fderiv_eq,fderiv_add (hfD.mul hdgD) (hgD.mul hdfD)]
  change (fderiv ℝ (fun x => f x * dg x) z + fderiv ℝ (fun x => g x * df x) z) a = _
  rw [fderiv_fun_mul hfD hdgD,fderiv_fun_mul hgD hdfD]
  simp only [add_apply,smul_apply,smul_eq_mul,df,dg,
    chartDirectionalDerivative]
  ring

/-- The exact compact-chart product law is stated in the physical complex
coordinate used by the original positive hyperbolic expression. -/
theorem chart_laplacian_mul (f g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (z : ℂ) (hz : z ∈ U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) :
    Laplacian.laplacian (f * g) z =
      Laplacian.laplacian f z * g z + f z * Laplacian.laplacian g z +
        2 * (chartDirectionalDerivative 1 f z * chartDirectionalDerivative 1 g z +
          chartDirectionalDerivative I f z * chartDirectionalDerivative I g z) := by
  have hfz := (hf z hz).contDiffAt (hU.mem_nhds hz)
  have hgz := (hg z hz).contDiffAt (hU.mem_nhds hz)
  have hfg : ContDiffAt ℝ 2 (f * g) z := hfz.mul hgz
  rw [chart_laplacian_eq_second_directions hfg,
    chart_laplacian_eq_second_directions hfz,chart_laplacian_eq_second_directions hgz,
    chart_second_directional_derivative_mul 1 z U hU hz f g hf hg,
    chart_second_directional_derivative_mul I z U hU hz f g hf hg]
  ring

end WP.V5.Spectral.SchulzeExact
