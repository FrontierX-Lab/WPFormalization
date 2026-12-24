import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.AllocatedDefinitions
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.ProductTransfer

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.BoundaryGraph
open Set Filter PositiveConvolution WP.V5.Stage1.GraphCoefficient
open scoped BigOperators Topology

lemma allocated_cusp_coefficient (P : PsiTheory) {b : ℕ} (p : Fin b → ℕ)
    (A : Finset (Fin b → ℕ)) (n : ℕ) :
    realCoeff (allocatedCuspNumerator P p A) n = ∑ a ∈ A, realCoeff (exteriorProduct P p a) n := by
  unfold allocatedCuspNumerator realCoeff coeff
  rw [iteratedDeriv_fun_sum (fun a _ =>
    (product_analyticAt P p a 0 (by simpa only [norm_zero] using Analysis.xCritical_pos_parameter)).contDiffAt)]
  simp only [Finset.sum_div,Complex.re_sum]

lemma allocated_cusp_value (P : PsiTheory) {b : ℕ} (p : Fin b → ℕ)
    (A : Finset (Fin b → ℕ)) (x : ℝ) :
    (allocatedCuspNumerator P p A (x : ℂ)).re = ∑ a ∈ A, (exteriorProduct P p a (x : ℂ)).re := by
  simp only [allocatedCuspNumerator,Complex.re_sum]

lemma allocated_cusp_nonnegative (P : PsiTheory) {b : ℕ} (p : Fin b → ℕ)
    (A : Finset (Fin b → ℕ)) (hp : ∀ i, 1 ≤ p i) (n : ℕ) :
    0 ≤ realCoeff (allocatedCuspNumerator P p A) n := by
  rw [allocated_cusp_coefficient]
  exact Finset.sum_nonneg (fun a _ => ((product_positiveJets P p a hp).coefficient_nonneg n).1)

lemma allocated_cusp_real_hasSum (P : PsiTheory) {b : ℕ} (p : Fin b → ℕ)
    (A : Finset (Fin b → ℕ)) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun n => realCoeff (allocatedCuspNumerator P p A) n * x^n)
      (allocatedCuspNumerator P p A (x : ℂ)).re := by
  have ha (z : ℂ) (hz : ‖z‖ < xCritical) : AnalyticAt ℂ (allocatedCuspNumerator P p A) z :=
    Finset.analyticAt_fun_sum _ (fun a _ => product_analyticAt P p a z hz)
  have hs := Complex.reCLM.hasSum (analytic_ball_hasSum _ xCritical Analysis.xCritical_pos_parameter ha
    (x : ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2))
  change HasSum (fun n => (coeff (allocatedCuspNumerator P p A) n * (x : ℂ)^n).re)
    (allocatedCuspNumerator P p A (x : ℂ)).re at hs
  simpa only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,realCoeff] using hs

/-- A source graph may restrict the finite genus assignments. Only its normal
Euler genus equation is assumed, never a function/estimate for the numerator. -/
theorem allocated_cusp_transfer (P : PsiTheory) :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧
      ∀ (b g d a₀ n : ℕ) (p : Fin b → ℕ) (A : Finset (Fin b → ℕ)),
      (∀ i, 1 ≤ p i) → (∀ a ∈ A, ∑ i, a i = g - d) →
      2*d + b + 16 ≤ g → a₀ ≤ n → M ≤ min (complexity g 1 : ℝ) ((n - 1 : ℕ) : ℝ) →
      ∀ x ∈ Ioo (0 : ℝ) xCritical,
      (2*(g : ℝ) - 1)*Psi x = (n : ℝ) - 1 →
        realCoeff (allocatedCuspNumerator P p A) (n - a₀) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
          K * x^((a₀ : ℤ) - 1) *
            ((allocatedCuspNumerator P p A (x : ℂ)).re / markedF P g 1 x) := by
  obtain ⟨K,M,hK,hM,hbound⟩ := actual_product_coefficient_transfer P
  refine ⟨K,M,hK,hM,?_⟩
  intro b g d a₀ n p A hp hA hg ha₀ hsize x hx hsaddle
  rw [allocated_cusp_coefficient,Finset.sum_div,allocated_cusp_value,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum (fun a ha => hbound b g d a₀ n p a hp (hA a ha) hg ha₀ hsize x hx hsaddle)

end WP.V5.Stage1.BoundaryGraph
