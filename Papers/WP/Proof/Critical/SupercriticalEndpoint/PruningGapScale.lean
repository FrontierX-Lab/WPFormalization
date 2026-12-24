import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningLength
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Definitions

/-! Normalization of the gap cutoff in (Q.5). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP.V5.EndpointWaists WP.V5.DenseGeometry

/-- The scalar (u^2/144) of Lemma M.1 at the Appendix Q cutoffs. -/
theorem qWaistRatio_gap_normalization (g n : ℕ) (C₁ c : ℝ) :
    qWaistRatio g n C₁ c ^ 2 / 144 =
      (c ^ 2 / 144) * (qPruningLength n ^ 2 / qWaistCutoff g n C₁ ^ 2) ∧
    qWaistRatio g n C₁ c ^ 2 / 144 =
      (c ^ 2 / (144 * C₁ ^ 2)) *
        (denseEpsilon g n ^ 2 / Real.log ((n : ℝ) + 2) ^ 4) := by
  constructor
  · unfold qWaistRatio qPruningLength
    ring
  · unfold qWaistRatio qWaistCutoff
    simp only [mul_pow, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_pow]
    rw [show 4 = 2 + 2 by decide, pow_add]
    simp only [mul_inv_rev]
    ring

end WP.V5.EndpointCuts
