import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalInteriorIdentification
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchCells
import Papers.WP.Proof.Analysis.ActionPositivity
import Papers.WP.Proof.Analysis.ParameterAnalytic
import Papers.WP.Proof.Analysis.BesselODE
import Mathlib.Analysis.Calculus.Taylor

/-! The actual angle-zero fugacity has a quadratic critical fold, whereas
the original half-type child partition has its nonzero first slope. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace WP.V5.Brownian.BC.CoefficientRoot

open WP WP.Analysis VertexRoot

/-- The original leaf fugacity parametrized by its Bessel inverse coordinate. -/
def leafFugacityAt (y : ℝ) : ℝ := XR y / Real.pi^2

/-- The true half-type child partition along the same inverse coordinate. -/
def halfPartitionAt (y : ℝ) : ℝ := markedReal (Real.pi / 2) (y / Real.pi^2)

@[simp] theorem leafFugacityAt_critical : leafFugacityAt y₀ = xiCrit :=
  criticalXi_eq_native

@[simp] theorem halfPartitionAt_critical : halfPartitionAt y₀ = ordinaryQ := by
  change (markedEntire (Real.pi / 2) (WP.V5.BC.criticalZ : ℂ)).re = Fcrit (Real.pi / 2)
  rw [markedEntire_critical, Complex.ofReal_re, criticalF_eq_native]

/-- The derivative is the literal half-type harmonic function. -/
theorem halfPartitionAt_hasDerivAt_critical :
    HasDerivAt halfPartitionAt (H (Real.pi / 2) / Real.pi^2) y₀ := by
  have hD := markedEntire_hasDerivAt (Real.pi / 2) (WP.V5.BC.criticalZ : ℂ)
  have h₁ : HasDerivAt (markedReal (Real.pi / 2)) (H (Real.pi / 2)) WP.V5.BC.criticalZ := by
    have he : (deriv X ((↑(Real.pi / 2) : ℂ)^2 * (WP.V5.BC.criticalZ : ℂ))).re =
        H (Real.pi / 2) := by
      have h := congrArg Complex.re (markedEntire_critical_deriv (Real.pi / 2))
      rw [hD.deriv, Complex.ofReal_re, criticalH_eq_native] at h
      exact h
    unfold markedReal
    simpa only [he] using hD.real_of_complex
  have h₂ := (hasDerivAt_id y₀).div_const (Real.pi^2)
  have h := h₁.comp y₀ (show HasDerivAt (fun y : ℝ => y / Real.pi^2)
    (1 / Real.pi^2) y₀ from h₂)
  convert h using 1
  · rfl
  · ring

private theorem iteratedDeriv_two_leafFugacity_critical :
    iteratedDeriv 2 leafFugacityAt y₀ = -xiCrit / y₀ := by
  have hD (y : ℝ) : deriv leafFugacityAt y = a y / Real.pi^2 :=
    ((XR_hasDerivAt y).div_const (Real.pi^2)).deriv
  have h₂ := ((a_hasDerivAt y₀).div_const (Real.pi^2)).deriv
  rw [show iteratedDeriv 2 leafFugacityAt = deriv (deriv leafFugacityAt) by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one],
    funext hD, h₂]
  have h := congrArg Complex.re (X_complex_ode (y₀ : ℂ))
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at h
  change y₀ * (iteratedDeriv 2 X (y₀ : ℂ)).re + xCritical = 0 at h
  rw [← criticalXi_eq_native, WP.V5.BC.criticalXi]
  field_simp [Real.pi_ne_zero, y₀_pos.ne']
  linear_combination h

/-- The true Bessel leaf fugacity has its exact quadratic critical loss. -/
theorem leafFugacityAt_critical_loss_tendsto :
    Tendsto (fun y : ℝ => (xiCrit - leafFugacityAt y) / (y - y₀)^2)
      (𝓝[<] y₀) (𝓝 (xiCrit / (2 * y₀))) := by
  have hA : ContDiff ℝ 2 leafFugacityAt :=
    (show AnalyticOnNhd ℝ XR univ from fun x _ => XR_analyticAt x).contDiff.div_const _
  have hD : deriv leafFugacityAt y₀ = 0 := by
    unfold leafFugacityAt
    rw [((XR_hasDerivAt y₀).div_const (Real.pi^2)).deriv, a_y₀_zero, zero_div]
  have hTaylor (y : ℝ) : taylorWithinEval leafFugacityAt 2 univ y₀ y =
      xiCrit - (xiCrit / (2 * y₀)) * (y - y₀)^2 := by
    rw [taylorWithinEval_succ leafFugacityAt 1 univ y₀ y,
      taylorWithinEval_succ leafFugacityAt 0 univ y₀ y, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_univ, iteratedDeriv_one, hD, smul_eq_mul,
      iteratedDeriv_two_leafFugacity_critical, leafFugacityAt_critical]
    ring
  have hRem := Real.taylor_tendsto (x₀ := y₀) convex_univ (mem_univ y₀) hA.contDiffOn
  rw [nhdsWithin_univ] at hRem
  simp_rw [hTaylor] at hRem
  have hc : Tendsto (fun _ : ℝ => xiCrit / (2 * y₀)) (𝓝[<] y₀)
      (𝓝 (xiCrit / (2 * y₀))) := tendsto_const_nhds
  have h := hc.sub (hRem.mono_left (nhdsWithin_le_nhds : 𝓝[<] y₀ ≤ 𝓝 y₀))
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y - y₀ ≠ 0 := sub_ne_zero.mpr (mem_Iio.mp hy).ne
  field_simp [hy']
  ring

end WP.V5.Brownian.BC.CoefficientRoot
