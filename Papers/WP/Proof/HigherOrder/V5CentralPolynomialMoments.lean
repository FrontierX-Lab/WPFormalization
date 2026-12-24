import Papers.WP.Proof.HigherOrder.PoissonCoefficientOperator
import Papers.WP.Proof.Statements.PoissonDefinitions

/-! Exact CG8 moments for the original normalized coefficient operator,
including zero frequency and m=0/1, with its prescribed h^-m scaling. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

theorem central_polynomial_moments_proved (h k m : ℕ) (hh : 1 ≤ h) :
    poissonOperator (fun z : ℂ × ℂ => (z.1-z.2)^m) h k =
      (h:ℂ)⁻¹^m*(((poissonCentralPolynomial m).eval (k:ℝ):ℝ):ℂ) ∧
    poissonCentralPolynomial 0 = 1 ∧ poissonCentralPolynomial 1 = 0 ∧
    (2 ≤ m → (poissonCentralPolynomial m).natDegree ≤ m/2 ∧
      (poissonCentralPolynomial m).coeff 0 = 0) := by
  refine ⟨?_, poissonCentralPolynomial_zero, poissonCentralPolynomial_one, ?_⟩
  · have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
    have he := poissonCoefficientOperator_central_moment (h : ℝ) hhR k m
    simpa only [poissonCoefficientOperator, poissonOperator, Complex.ofReal_natCast,
      div_eq_mul_inv, inv_pow, mul_comm] using he
  · intro hm
    exact ⟨poissonCentralPolynomial_natDegree m, poissonCentralPolynomial_constant m (by omega)⟩

end WP.HigherOrder.V5
