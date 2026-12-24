import Papers.WP.Proof.HigherOrder.V5GaussianExactContour

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_complex_exponential_real (h w : ℝ) :
    Complex.exp (-(h:ℂ)*(w:ℂ)^2/2)=(Real.exp (-(h/2)*w^2):ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma gaussian_normalization_constant :
    (Real.sqrt (2*Real.pi):ℂ)/(2*(Real.pi:ℂ))=1/(Real.sqrt (2*Real.pi):ℂ) := by
  have hs : (Real.sqrt (2*Real.pi):ℂ)^2=2*(Real.pi:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (show 0 < 2*Real.pi by positivity)).ne'
  field_simp
  exact hs

/-- Exact integration of the literal Taylor polynomial, including its
Jacobian coefficients and all odd terms. -/
lemma gaussian_actual_polynomial_moments (f : ℂ → ℂ) (h : ℝ) (hh : 0 < h) (m : ℕ) :
    Integrable (fun w : ℝ => Complex.exp (-(h:ℂ)*(w:ℂ)^2/2)*gaussianTaylor f (2*(m+1)) w) ∧
    (Real.sqrt h/(2*Real.pi):ℂ)*
      (∫ w : ℝ,Complex.exp (-(h:ℂ)*(w:ℂ)^2/2)*gaussianTaylor f (2*(m+1)) w)=
      (1/Real.sqrt (2*Real.pi):ℂ)*∑ j ∈ Finset.range (m+1),
        iteratedDeriv (2*j) f 0/((2:ℂ)^j*(j.factorial:ℂ)*(h:ℂ)^j) := by
  have heq : (fun w : ℝ => Complex.exp (-(h:ℂ)*(w:ℂ)^2/2)*gaussianTaylor f (2*(m+1)) w)=
      (fun w : ℝ => Real.exp (-(h/2)*w^2) •
        (∑ j ∈ Finset.range (2*(m+1)),WP.coeff f j*(w:ℂ)^j)) := by
    funext w
    rw [gaussian_complex_exponential_real]
    rfl
  rw [heq]
  refine ⟨gaussian_polynomial_integrable h hh (m+1) (WP.coeff f),?_⟩
  have he := gaussian_polynomial_exact h hh (m+1) (WP.coeff f)
  change (Real.sqrt h:ℂ)/(2*(Real.pi:ℂ))*_= _
  calc _ = ((Real.sqrt h:ℂ)*
          (∫ w : ℝ,Real.exp (-(h/2)*w^2) •
            (∑ j ∈ Finset.range (2*(m+1)),WP.coeff f j*(w:ℂ)^j)))/(2*(Real.pi:ℂ)) := by ring
       _ = ((Real.sqrt (2*Real.pi):ℂ)*
          (∑ j ∈ Finset.range (m+1), WP.coeff f (2*j)*(Nat.doubleFactorial (2*j-1):ℂ)/(h:ℂ)^j))/(2*(Real.pi:ℂ)) := by rw [he]
       _ = ((Real.sqrt (2*Real.pi):ℂ)/(2*(Real.pi:ℂ)))*
          (∑ j ∈ Finset.range (m+1), WP.coeff f (2*j)*(Nat.doubleFactorial (2*j-1):ℂ)/(h:ℂ)^j) := by ring
       _ = _ := by
         rw [gaussian_normalization_constant]
         congr 1
         apply Finset.sum_congr rfl
         intro j _hj
         rw [gaussian_even_moment_derivative_identity]
         ring

end WP.HigherOrder.V5
