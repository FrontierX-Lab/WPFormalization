import Papers.WP.Proof.Analysis.RoucheLogDeriv
import Papers.WP.Proof.Analysis.ArgumentPrinciple
import Papers.WP.Proof.Analysis.DivisorZeroCount

/-! Rouché's theorem in the form needed for an injective prescribed family of zeros. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.Analysis
open Complex Metric Function

/-- Rouché's theorem for functions analytic near the closed disk, expressed
using the actual divisors. -/
theorem rouche_divisor_sum_eq_on (f g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 R))
    (hboundary : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z - g z‖ < ‖g z‖) :
    (∑ᶠ z, MeromorphicOn.divisor f (Metric.closedBall 0 R) z) =
      ∑ᶠ z, MeromorphicOn.divisor g (Metric.closedBall 0 R) z := by
  have hgn : ∀ z ∈ Metric.sphere (0 : ℂ) R, g z ≠ 0 := by
    intro z hz hzero
    have hh := hboundary z hz
    simp only [hzero, sub_zero, norm_zero] at hh
    exact (not_lt_of_ge (norm_nonneg (f z))) hh
  have hfn : ∀ z ∈ Metric.sphere (0 : ℂ) R, f z ≠ 0 := by
    intro z hz hzero
    simpa [hzero] using hboundary z hz
  have hint := circleIntegral_logDeriv_eq_of_norm_sub_lt_on f g 0 R hR.le
    (hf.mono Metric.sphere_subset_closedBall) (hg.mono Metric.sphere_subset_closedBall)
    hboundary
  rw [circleIntegral_logDeriv_eq_divisor_sum_on f R hR hf hfn,
    circleIntegral_logDeriv_eq_divisor_sum_on g R hR hg hgn] at hint
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hh := mul_left_cancel₀ hc hint
  exact_mod_cast hh

/-- Strict boundary comparison equates entire zero counts with multiplicity. -/
theorem rouche_divisor_sum_eq (f g : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (R : ℝ) (hR : 0 < R)
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z - g z‖ < ‖g z‖) :
    (∑ᶠ z, MeromorphicOn.divisor f (Metric.closedBall 0 R) z) =
      ∑ᶠ z, MeromorphicOn.divisor g (Metric.closedBall 0 R) z :=
  rouche_divisor_sum_eq_on f g R hR
    (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z)
    (fun z hz => hb z (by simpa [Metric.mem_sphere] using hz))

/-- An injective family of as many actual zeros as the simple reference family exhausts
all zeros after a strict Rouché comparison, and all of its zeros are simple. -/
theorem rouche_prescribed_simple_zeros {ι : Type*} [Fintype ι]
    (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (R : ℝ) (hR : 0 < R)
    (hboundary : ∀ z : ℂ, ‖z‖ = R → ‖f z - g z‖ < ‖g z‖)
    (reference target : ι → ℂ)
    (hreference : Function.Injective reference ∧
      (∀ i, ‖reference i‖ < R ∧ g (reference i) = 0 ∧ deriv g (reference i) ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ < R → g z = 0 → ∃ i, z = reference i))
    (htarget : Function.Injective target)
    (hzeros : ∀ i, ‖target i‖ < R ∧ f (target i) = 0) :
    Function.Injective target ∧
      (∀ i, ‖target i‖ < R ∧ f (target i) = 0 ∧ deriv f (target i) ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ < R → f z = 0 → ∃ i, z = target i) := by
  have hgn : ∀ z ∈ Metric.sphere (0 : ℂ) R, g z ≠ 0 := by
    intro z hz hzero
    have hh := hboundary z (by simpa [Metric.mem_sphere] using hz)
    simp only [hzero, sub_zero, norm_zero] at hh
    exact (not_lt_of_ge (norm_nonneg (f z))) hh
  have hfn : ∀ z ∈ Metric.sphere (0 : ℂ) R, f z ≠ 0 := by
    intro z hz hzero
    simpa [hzero] using hboundary z (by simpa [Metric.mem_sphere] using hz)
  let d := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R)
  have hd : d.support.Finite := d.finiteSupport (isCompact_closedBall 0 R)
  have hnn : ∀ z, 0 ≤ d z :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (fun z _ => hf.analyticAt z)
  have hroots : ∀ i, d (target i) ≠ 0 := by
    intro i
    exact (mem_closedBall_divisor_support_iff hf R hR hfn (target i)).mpr (hzeros i)
  have hsum : (∑ᶠ z, d z) = Fintype.card ι := by
    rw [rouche_divisor_sum_eq f g hf hg R hR hboundary]
    exact divisor_sum_eq_card_of_simple_zero_catalog hg R hR hgn reference
      hreference.1 hreference.2.1 hreference.2.2
  obtain ⟨hone, hexhaust⟩ := finite_nonnegative_weight_exhaustion (d : ℂ → ℤ) hd hnn
    target htarget hroots hsum
  refine ⟨htarget, ?_, ?_⟩
  · intro i
    refine ⟨(hzeros i).1, (hzeros i).2, ?_⟩
    exact ((divisor_eq_one_iff_simple_zero (fun z _ => hf.analyticAt z)
      (mem_closedBall_zero_iff.mpr (hzeros i).1.le)).mp (hone i)).2
  · intro z hz hfz
    exact hexhaust z ((mem_closedBall_divisor_support_iff hf R hR hfn z).mpr ⟨hz, hfz⟩)

end WP.Analysis
