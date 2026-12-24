import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Perfect

/-! Clearing the simple spectral pole identifies the exact operator
residue of the signed end, hence its trace in the actual period basis. -/

noncomputable section
set_option autoImplicit false

open Set Filter InnerProductSpace ContinuousLinearMap
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem right_spectral_difference_ne_zero (p z : ℂ)
    (hp : (1 / 2 : ℝ) < p.re) (hz : (1 / 2 : ℝ) < z.re) (hNe : z ≠ p) :
    p * (1 - p) - z * (1 - z) ≠ 0 := by
  rw [show p * (1 - p) - z * (1 - z) = (z - p) * (z - (1 - p)) by ring]
  apply mul_ne_zero (sub_ne_zero.mpr hNe)
  intro h
  have hRe := congrArg Complex.re (sub_eq_zero.mp h)
  rw [Complex.sub_re, Complex.one_re] at hRe
  linarith

/-- The analytic Green factors and the original spectral decomposition
have the same residue whenever they agree off the original small pole. -/
theorem physical_signed_end_pole_operator_matches {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (p : ℂ) (hp : (1 / 2 : ℝ) < p.re) (A P C : ℂ → B) (q : B)
    (hA : ContinuousAt A p) (hP : ContinuousAt P p) (hC : ContinuousAt C p)
    (hEq : ∀ z : ℂ, (1 / 2 : ℝ) < z.re → z ≠ p →
      let δ := p * (1 - p) - z * (1 - z)
      A z + δ⁻¹ • P z = C z + δ⁻¹ • q) : P p = q := by
  let V := {z : ℂ | (1 / 2 : ℝ) < z.re}
  let S := V \ {p}
  let δ (z : ℂ) := p * (1 - p) - z * (1 - z)
  let a (z : ℂ) := δ z • A z + P z
  let b (z : ℂ) := δ z • C z + q
  have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hpV : p ∈ V := hp
  have hDS : 𝓝[S] p = 𝓝[≠] p :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hpV))
  have : (𝓝[S] p).NeBot := by rw [hDS]; infer_instance
  have hδ : Continuous δ :=
    continuous_const.sub (continuous_id.mul (continuous_const.sub continuous_id))
  have hAC : ContinuousAt a p := (hδ.continuousAt.smul hA).add hP
  have hBC : ContinuousAt b p := (hδ.continuousAt.smul hC).add continuousAt_const
  have hRead : a =ᶠ[𝓝[S] p] b := by
    filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with z hz
    have hzV : (1 / 2 : ℝ) < z.re := hz.1
    have hzP : z ≠ p := hz.2
    have hd : δ z ≠ 0 := right_spectral_difference_ne_zero p z hp hzV hzP
    have hLocal : A z + (δ z)⁻¹ • P z = C z + (δ z)⁻¹ • q := hEq z hzV hzP
    have h := congrArg (fun v : B => δ z • v) hLocal
    simpa only [a, b, smul_add, smul_smul, mul_inv_cancel₀ hd, one_smul] using h
  have ha := hAC.tendsto.mono_left (nhdsWithin_le_nhds (s := S))
  have hb := hBC.tendsto.mono_left (nhdsWithin_le_nhds (s := S))
  have h := tendsto_nhds_unique ha (hb.congr' hRead.symm)
  simpa only [a, b, δ, sub_self, zero_smul, zero_add] using h

/-- After matching the original observed unit-mode projection, the trace
of the crossed band factors at the pole is the measured mode mass. -/
theorem physical_signed_end_pole_trace_matches_mode {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis I ℂ H) (p : ℂ) (hp : (1 / 2 : ℝ) < p.re)
    (A P C : ℂ → H →L[ℂ] H) (v : H)
    (hA : ContinuousAt A p) (hP : ContinuousAt P p) (hC : ContinuousAt C p)
    (hEq : ∀ z : ℂ, (1 / 2 : ℝ) < z.re → z ≠ p →
      let δ := p * (1 - p) - z * (1 - z)
      A z + δ⁻¹ • P z = C z + δ⁻¹ • rankOne ℂ v v) :
    HasSum (fun i => inner ℂ (e i) (P p (e i))) ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [physical_signed_end_pole_operator_matches p hp A P C _ hA hP hC hEq]
  have hNorm : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [← hNorm]
  refine (e.hasSum_inner_mul_inner v v).congr_fun ?_
  intro i
  rw [rankOne_apply, inner_smul_right]

end WP.V5.Spectral.SchulzeExact
