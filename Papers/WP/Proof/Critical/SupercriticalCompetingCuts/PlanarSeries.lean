import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarAnalytic
import Papers.WP.Proof.Volumes.MarkedGeneratingPositivity
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP

/-- The original planar derivative series controls EVERY partial cusp sum,
including the genus-zero r=2 case; no stable-r restriction is invented. -/
lemma planar_derivative_partial_sum_le (P : PsiTheory) (r : ℕ) (hr : 1 ≤ r)
    (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) (N : ℕ) :
    (∑ a ∈ Finset.range N,realCoeff (iteratedDeriv r (Phi P 0)) a*x^a) ≤
      markedF P 0 r x := by
  have hn : ‖(x:ℂ)‖ < xCritical := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  have hs := (marked_generating_hasSum P 0 r (x:ℂ) hn).mapL Complex.reCLM
  have ht : HasSum (fun a => realCoeff (iteratedDeriv r (Phi P 0)) a*x^a)
      (markedF P 0 r x) := by
    simpa only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,realCoeff,markedF,Complex.reCLM_apply] using hs
  have hnon (a : ℕ) : 0 ≤ realCoeff (iteratedDeriv r (Phi P 0)) a*x^a := by
    apply mul_nonneg _ (pow_nonneg hx.1 a)
    rw [WP.FixedGenus.derivative_coefficient_volume]
    exact div_nonneg (volumeModel_nonneg_nonempty P 0 (a+r) (by omega)) (by positivity)
  exact (ht.summable.sum_le_tsum _ (fun a _ => hnon a)).trans_eq ht.tsum_eq

end WP.V5.CompetingCuts
