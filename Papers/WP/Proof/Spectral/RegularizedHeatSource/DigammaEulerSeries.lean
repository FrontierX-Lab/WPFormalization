import Papers.WP.Proof.Spectral.RegularizedHeatSource.GammaSeqDerivativeLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The printed gamma logarithmic derivative is the genuine limit of
the finite reciprocal sums from Euler's original Gamma approximants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open Filter
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- The exact complex logarithmic derivative of the finite Euler Gamma
approximant is a logarithm minus its reciprocal sum. -/
theorem original_gamma_sequence_log_derivative
    {s : ℂ} (hs : 0<s.re) {n : ℕ} (hn : n≠0) :
    logDeriv (fun z => Complex.GammaSeq z n) s =
      (Real.log (n:ℝ):ℂ)-∑ j ∈ Finset.range (n+1), (s+(j:ℂ))⁻¹ := by
  have hN : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  have hNf : (n.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hE (j : ℕ) : s+(j:ℂ)≠0 := by
    intro h
    have hR := congrArg Complex.re h
    simp only [Complex.add_re,Complex.natCast_re,Complex.zero_re] at hR
    linarith only [hR,hs,Nat.cast_nonneg (α:=ℝ) j]
  have hD (j : ℕ) : DifferentiableAt ℂ (fun z : ℂ => z+(j:ℂ)) s :=
    differentiableAt_id.add_const _
  let U (z : ℂ) := (n:ℂ)^z*(n.factorial:ℂ)
  let V (z : ℂ) := ∏ j ∈ Finset.range (n+1), (z+(j:ℂ))
  have hU : U s≠0 := mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hN)) hNf
  have hV : V s≠0 := Finset.prod_ne_zero_iff.mpr fun j _ => hE j
  have hCU : DifferentiableAt ℂ U s := by
    have hPow : DifferentiableAt ℂ (fun z : ℂ => (n:ℂ)^z) s :=
      differentiableAt_id.const_cpow (Or.inl hN)
    exact hPow.mul_const _
  have hCV : DifferentiableAt ℂ V s :=
    DifferentiableAt.fun_finsetProd (u := Finset.range (n+1)) (fun j _ => hD j)
  change logDeriv (fun z => U z/V z) s=_
  rw [logDeriv_fun_div s hU hV hCU hCV]
  have hLogU : logDeriv U s=(Real.log (n:ℝ):ℂ) := by
    change logDeriv (fun z : ℂ => (n:ℂ)^z*(n.factorial:ℂ)) s=_
    rw [logDeriv_mul_const s _ hNf,Complex.logDeriv_const_cpow hN]
    change Complex.log ((n:ℝ):ℂ)=(Real.log (n:ℝ):ℂ)
    exact (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  have hLogV : logDeriv V s=∑ j ∈ Finset.range (n+1), (s+(j:ℂ))⁻¹ := by
    change logDeriv (fun z : ℂ => ∏ j ∈ Finset.range (n+1), (z+(j:ℂ))) s=_
    rw [logDeriv_fun_prod (fun j _ => hE j) (fun j _ => hD j)]
    apply Finset.sum_congr rfl
    intro j _
    have hd : HasDerivAt (fun z : ℂ => z+(j:ℂ)) 1 s :=
      (hasDerivAt_id s).add_const _
    rw [logDeriv_apply,hd.deriv,one_div]
  rw [hLogU,hLogV]

/-- The finite reciprocal-sum expression converges to the exact original
logarithmic derivative of the complex Gamma function. -/
theorem tendsto_original_digamma_reciprocal_sum
    (s : ℂ) (hs : 0<s.re) :
    Tendsto (fun n : ℕ => (Real.log (n:ℝ):ℂ)-
      ∑ j ∈ Finset.range (n+1), (s+(j:ℂ))⁻¹) atTop (𝓝 (Complex.digamma s)) := by
  have h := (tendsto_original_gamma_sequence_derivative_one_line s hs).div
    (Complex.GammaSeq_tendsto_Gamma s) (Complex.Gamma_ne_zero_of_re_pos hs)
  change Tendsto (fun n : ℕ => logDeriv (fun z => Complex.GammaSeq z n) s) atTop
    (𝓝 (Complex.digamma s)) at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  exact original_gamma_sequence_log_derivative hs hn

end WP.V5.Stage1.RegularizedHeat
