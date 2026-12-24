import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EnvelopeScale
import Papers.WP.Proof.Coefficients.V5StableEnvelope.PositiveMarking

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EnvelopeBridge
open Set Analysis WP.RandomGeometry WP.V5.Stage1.StableEnvelope

/-- Every positive marking order and stable genus, including genus zero,
with the single existing envelope constant absorbed into C^p. -/
theorem upper (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ i p : ℕ, 1 ≤ p → 1 ≤ complexity i p →
      ∀ x ∈ Ico (0 : ℝ) xCritical,
      markedF P i p x ≤ C^p * (4 : ℝ)^(-(i : ℤ)) *
        Real.Gamma (complexity i p : ℝ) / Real.sqrt (complexity i p : ℝ) *
        endpointZ x ^ (-(complexity i p : ℤ)) *
        Real.rpow (endpointRho x) ((p : ℝ)/2) := by
  obtain ⟨D,hD,hbound⟩ := all_positive_marking_component_envelope P
  let C := max D 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 1).trans_le hC1
  refine ⟨C,hC,?_⟩
  intro i p hp hd x hx
  have hs : Stable i p := by unfold Stable complexity at *;omega
  have hY := inverseY_branch x hx
  have hb := hbound i p hp hs (inverseY x) hY.1
  rw [hY.2,← literalScale_eq_component] at hb
  have hscale : 0 ≤ literalScale i p x := (literalScale_pos i p hs x hx).le
  have hpow : C ≤ C^p := by
    simpa only [pow_one] using pow_le_pow_right₀ hC1 hp
  have hDC : D ≤ C^p := (le_max_left _ _).trans hpow
  calc
    _ ≤ D * literalScale i p x := hb
    _ ≤ C^p * literalScale i p x := mul_le_mul_of_nonneg_right hDC hscale
    _ = _ := by rw [literalScale_eq_endpoint];ring

/-- The same p=1 parent scale, at the identical x and actual endpoint
functions; no approximate action or moving normalization is substituted. -/
theorem lower (P : PsiTheory) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℕ, 1 ≤ g → ∀ x ∈ Ico (0 : ℝ) xCritical,
      c * (4 : ℝ)^(-(g : ℤ)) *
        Real.Gamma (2*(g : ℝ)-1) / Real.sqrt (2*(g : ℝ)-1) *
        Real.rpow (endpointZ x) (-(2*(g : ℝ)-1)) *
        Real.sqrt (endpointRho x) ≤ markedF P g 1 x := by
  obtain ⟨c,hc,hbound⟩ := literal_parent_lower P
  refine ⟨c,hc,?_⟩
  intro g hg x hx
  have hs : Stable g 1 := by unfold Stable;omega
  have hb := hbound g hs x hx
  rw [parentScale_eq_endpoint g hg] at hb
  convert hb using 1 <;> ring

end WP.V5.DenseGeometry.EnvelopeBridge
