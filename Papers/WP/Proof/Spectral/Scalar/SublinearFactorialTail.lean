import Papers.WP.Proof.Spectral.Scalar.SublinearFactorialOutsideMaximum
import Papers.WP.Proof.Spectral.Scalar.FactorialEndpointSum

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMovingNumerics
open Finset WP.V5.Task2.CriticalMoving

/-- Both complete original Appendix S finite-sum assertions, with the SAME
quantifiers and all capped-root sectors. C=16 is an absolute witness. -/
theorem sublinear_factorial_tail_proved :
    (∀ w K : ℕ, 1 ≤ w → factorialConvolution w K ≤ 3^(w-1)*(K.factorial : ℝ)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w K q : ℕ, 1 ≤ w → 1 ≤ q → q ≤ K/4 →
      q ≤ K/w → factorialOutsideMaximum w K q ≤
        C^w*w*(q.factorial : ℝ)*((K-q).factorial : ℝ) := by
  refine ⟨sublinear_factorial_convolution_proved,16,by norm_num,?_⟩
  intro w K q hw hq hqK hqw
  by_cases hw1 : w=1
  · subst w
    rw [factorialOutsideMaximum_one K q hq]
    positivity
  have hw2 : 2 ≤ w := by omega
  have ht := factorialOutsideMaximum_twofactor_bound w K q hw2 hq hqw
  have he := factorial_endpoint_sum K q hq hqK
  have hpow : (3 : ℝ)^(w-2)*16 ≤ (16 : ℝ)^w := by
    have hsplit : w=(w-2)+2 := by omega
    calc
      _ ≤ (16 : ℝ)^(w-2)*16^2 := by gcongr <;> norm_num
      _ = _ := by rw [←pow_add,←hsplit]
  calc
    _ ≤ (3 : ℝ)^(w-2)*w*
        (∑ a ∈ Icc q (K-q), (a.factorial : ℝ)*((K-a).factorial : ℝ)) := ht
    _ ≤ (3 : ℝ)^(w-2)*w*(16*(q.factorial : ℝ)*((K-q).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((3 : ℝ)^(w-2)*16)*w*(q.factorial : ℝ)*((K-q).factorial : ℝ) := by ring
    _ ≤ _ := by gcongr

end WP.V5.Stage1.CriticalMovingNumerics
