import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FiniteSpectralPolynomial
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LogDerivativeAssembly
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.RetainedEulerProduct

/-! The initial normalized Euler product supplies the continuous nonzero
value at two for the actual regularized trace integration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set WP.V5.Spectral.ModelZeta
open scoped NNReal

namespace WP.V5.Spectral.SchulzeExact

set_option maxHeartbeats 850000 in
/-- Once the original full small spectral polynomial is jointly continuous,
the right-half-plane Euler product already supplies the exact anchor. -/
theorem actual_regularized_euler_anchor_continuous
    (F : NormalSourceFamily) (hFinite : fullSmallSpectrumFinite F)
    (hPjoint : ContinuousOn (fun p : ℝ≥0 × ℂ => fullSmallSpectralPolynomial F p.1 p.2)
      {p | p.2 ∈ rightHalfPlane (1 / 2)}) :
    Continuous (fun s => actualEulerProduct s 2 /
      (sourceEdgeFactor s 2 * fullSmallSpectralPolynomial F s 2)) := by
  let i (s : ℝ≥0) : ℝ≥0 × ℂ := (s,2)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hTwo : 1 < (2 : ℂ).re := by norm_num
  have hi₁ : MapsTo i univ {p | 1 < p.2.re} := fun _ _ => hTwo
  have hi₂ : MapsTo i univ {p | p.2 ∈ rightHalfPlane (1 / 2)} := fun _ _ => by
    change (1 / 2 : ℝ) < (2 : ℂ).re
    linarith only [hTwo]
  have hEuler : Continuous (fun s : ℝ≥0 => actualEulerProduct s 2 / sourceEdgeFactor s 2) := by
    let E (p : ℝ≥0 × ℂ) := actualEulerProduct p.1 p.2 / sourceEdgeFactor p.1 p.2
    change Continuous (E ∘ i)
    have hE : ContinuousOn E {p | 1 < p.2.re} := actual_normalized_initial_euler_continuous
    exact continuousOn_univ.mp (hE.comp hi.continuousOn hi₁)
  have hP : Continuous (fun s : ℝ≥0 => fullSmallSpectralPolynomial F s 2) := by
    let P (p : ℝ≥0 × ℂ) := fullSmallSpectralPolynomial F p.1 p.2
    change Continuous (P ∘ i)
    have hPQ : ContinuousOn P {p | p.2 ∈ rightHalfPlane (1 / 2)} := hPjoint
    exact continuousOn_univ.mp (hPQ.comp hi.continuousOn hi₂)
  have hPNZ (s : ℝ≥0) : fullSmallSpectralPolynomial F s 2 ≠ 0 :=
    fullSmallSpectralPolynomial_nonzero_on_initial_domain F hFinite s _ hTwo
  have hE : Continuous (fun s : ℝ≥0 =>
      (actualEulerProduct s 2 / sourceEdgeFactor s 2) / fullSmallSpectralPolynomial F s 2) :=
    hEuler.div hP hPNZ
  have hEq : (fun s : ℝ≥0 => (actualEulerProduct s 2 / sourceEdgeFactor s 2) /
      fullSmallSpectralPolynomial F s 2) = _ :=
    funext fun _ => div_div _ _ _
  exact hEq ▸ hE

/-- The original continuation and full-spectrum regularization reduce to
the actual spectral polynomial and pole-subtracted trace data. -/
theorem schulze_targets_of_trace_and_spectrum
    (F : NormalSourceFamily) (L : ℝ≥0 → ℂ → ℂ)
    (hFinite : fullSmallSpectrumFinite F)
    (hPjoint : ContinuousOn (fun p : ℝ≥0 × ℂ => fullSmallSpectralPolynomial F p.1 p.2)
      {p | p.2 ∈ rightHalfPlane (1 / 2)})
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) (rightHalfPlane (1 / 2)))
    (hLjoint : ContinuousOn (fun p : ℝ≥0 × ℂ => L p.1 p.2)
      {p | p.2 ∈ rightHalfPlane (1 / 2)})
    (hDeriv : ∀ s z, z ∈ rightHalfPlane 1 →
      HasDerivAt (fun w => actualEulerProduct s w /
        (sourceEdgeFactor s w * fullSmallSpectralPolynomial F s w))
        (L s z * (actualEulerProduct s z /
          (sourceEdgeFactor s z * fullSmallSpectralPolynomial F s z))) z) :
    JointNormalizedContinuityTarget ∧ FullSmallRegularizationTarget F :=
  schulze_targets_of_regularized_log_derivative F L hFinite
    (fun s => (fullSmallSpectralPolynomial_analytic F hFinite s).mono (subset_univ _)) hPjoint
    (fullSmallSpectralPolynomial_nonzero_on_initial_domain F hFinite) hL hLjoint
    (actual_regularized_euler_anchor_continuous F hFinite hPjoint)
    (fun s => actual_euler_ne_zero s 2 (by norm_num)) hDeriv

end WP.V5.Spectral.SchulzeExact
