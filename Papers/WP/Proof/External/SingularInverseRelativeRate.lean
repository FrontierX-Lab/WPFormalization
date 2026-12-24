import Papers.WP.Proof.External.SingularInverseRelativeRateScope
import Papers.WP.Proof.External.BCSingularInverseComposition
import Papers.WP.Proof.Analysis.GaussianSaddleRelative

/-! A relative bound for the normalized inverse-composition coefficients.
The coefficient integral is centered at the positive critical point. -/

noncomputable section

namespace WP.Analysis.Classical

open WP.V5.Brownian.BC.CoefficientRoot.Classical

theorem ordinary_singular_inverse_relative_rate :
    SingularInverseRelativeRateCandidate.ExactTarget := by
  intro φ Y r τ hτ hτr hφ hCoeffs h0 h1 _h2 hCritical hb hd hY hY0 hYEq ψ hψ hψd
  have hc0 : 0 < (WP.coeff φ 0).re := by simpa [WP.coeff] using h0
  have hc1 : 0 < (WP.coeff φ 1).re := by simpa [WP.coeff] using h1
  obtain ⟨q, a, B, β, v, R, A, K, hq, ha, hβ, hv, hB, hAmp, hDom,
    hR, hR0, hExp, hA, hea, hLimit, hRatio⟩ :=
    inverse_composition_saddle hτ hτr hφ hCoeffs hc0 hc1 hCritical hb hd hY hY0 hYEq hψ hψd
  obtain ⟨C, hC, hBound⟩ :=
    gaussian_saddle_relative_bound hq ha hβ hv hB hAmp hDom R A hR hR0 hExp hA hea
  have hK : K ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hLimit
    exact zero_ne_one hLimit
  refine ⟨‖K‖ * C, mul_pos (norm_pos_iff.mpr hK) hC, 1, le_rfl, ?_⟩
  rintro (_ | n) hn
  · omega
  let b := (φ (τ : ℂ)).re
  let d := (iteratedDeriv 2 φ (τ : ℂ)).re
  let D := Real.sqrt (2 * b / d) / (2 * Real.sqrt Real.pi)
  change ‖((τ / b : ℝ) : ℂ) ^ n.succ * WP.coeff (ψ ∘ Y) n.succ /
    (deriv ψ (τ : ℂ) * (D : ℂ) * (((n.succ : ℝ) ^ (-3 / 2 : ℝ) : ℝ) : ℂ)) - 1‖ ≤ _
  rw [← hRatio n, ← hLimit, ← mul_sub, norm_mul, mul_div_assoc ‖K‖ C]
  exact mul_le_mul_of_nonneg_left (hBound n) (norm_nonneg K)

end WP.Analysis.Classical
