import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SmallSpectralPoleFactor

/-! Every negative shifted test is realized by the literal Euler parameter. -/

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace WP.V5.Spectral.SchulzeExact

/-- The exact spectral value of a real point in the original Euler half-plane. -/
theorem negative_test_as_euler_point (a : ℝ≥0) :
    ∃ r : ℝ, 1 < r ∧ (r : ℂ) * (1 - (r : ℂ)) = -((1 + (a : ℝ) : ℝ) : ℂ) := by
  have ha : 0 ≤ (a : ℝ) := a.property
  let A := 5 + 4 * (a : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hs : 1 < Real.sqrt A := by
    have h := Real.sq_sqrt hA
    have hp := Real.sqrt_nonneg A
    dsimp [A] at h
    by_contra! hc
    have hsq := mul_le_mul hc hc hp zero_le_one
    nlinarith only [h, ha, hsq]
  let r := (1 + Real.sqrt A) / 2
  refine ⟨r, by dsimp [r]; linarith only [hs], ?_⟩
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  apply congrArg Complex.ofReal
  have h := Real.sq_sqrt hA
  dsimp only [A] at h
  dsimp only [r]
  nlinarith only [h]


end WP.V5.Spectral.SchulzeExact
