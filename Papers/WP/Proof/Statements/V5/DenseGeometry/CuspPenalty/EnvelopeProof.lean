import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EnvelopeBounds

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry
open Set

/-- Complete original R.10, retaining every positive marking and the
one-marking parent on the SAME rho,Z scale. -/
theorem cusp_penalty_envelope_proved (P : PsiTheory) :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∃ g₀ : ℕ, ∀ x ∈ Ioo x₀ xCritical,
      (∀ i p : ℕ, 1 ≤ p → 1 ≤ complexity i p →
        markedF P i p x ≤ C^p * (4 : ℝ)^(-(i : ℤ)) *
          Real.Gamma (complexity i p : ℝ) / Real.sqrt (complexity i p : ℝ) *
          endpointZ x ^ (-(complexity i p : ℤ)) *
          Real.rpow (endpointRho x) ((p : ℝ)/2)) ∧
      (∀ g : ℕ, g₀ ≤ g → 1 ≤ g →
        c * (4 : ℝ)^(-(g : ℤ)) *
          Real.Gamma (2*(g : ℝ)-1) / Real.sqrt (2*(g : ℝ)-1) *
          Real.rpow (endpointZ x) (-(2*(g : ℝ)-1)) *
          Real.sqrt (endpointRho x) ≤ markedF P g 1 x) := by
  obtain ⟨C,hC,hupper⟩ := EnvelopeBridge.upper P
  obtain ⟨c,hc,hlower⟩ := EnvelopeBridge.lower P
  refine ⟨c,C,xCritical/2,hc,hC,half_pos Analysis.xCritical_pos_parameter,
    half_lt_self Analysis.xCritical_pos_parameter,0,?_⟩
  intro x hx
  have hxi : x ∈ Ico (0 : ℝ) xCritical :=
    ⟨(half_pos Analysis.xCritical_pos_parameter).le.trans hx.1.le,hx.2⟩
  exact ⟨fun i p hp hd => hupper i p hp hd x hxi,
    fun g _hg hg => hlower g hg x hxi⟩

end WP.V5.DenseGeometry
