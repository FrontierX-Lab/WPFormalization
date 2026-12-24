import Papers.WP.Proof.Coefficients.V5GraphCoefficient.ProductTransfer

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open Set Filter
open scoped BigOperators Topology

lemma graph_coefficient_sum (P : PsiTheory) {b : ℕ} (p : Fin b → ℕ) (g d j : ℕ) :
    realCoeff (graphNumerator P p g d) j =
      ∑ a ∈ genusAllocations b g d, realCoeff (exteriorProduct P p (fun i => (a i).val)) j := by
  unfold graphNumerator realCoeff coeff
  rw [iteratedDeriv_fun_sum (fun a _ =>
    (product_analyticAt P p (fun i => (a i).val) 0
      (by simpa only [norm_zero] using Analysis.xCritical_pos_parameter)).contDiffAt)]
  simp only [Finset.sum_div,Complex.re_sum]

lemma graph_value_sum (P : PsiTheory) {b : ℕ} (p : Fin b → ℕ) (g d : ℕ) (x : ℝ) :
    (graphNumerator P p g d (x : ℂ)).re =
      ∑ a ∈ genusAllocations b g d, (exteriorProduct P p (fun i => (a i).val) (x : ℂ)).re := by
  simp only [graphNumerator,Complex.re_sum]

/-- Literal finite exterior genus-sum version of T.4, uniform on the entire
subcritical interval. All source index shifts and the zero inherited-cusp case
are retained; no coefficient estimate is an input. -/
theorem graph_coefficient_transfer (P : PsiTheory) :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧
      ∀ (b g d a₀ n : ℕ) (p : Fin b → ℕ),
      (∀ i, 1 ≤ p i) → 2*d + b + 16 ≤ g → a₀ ≤ n →
      M ≤ min (complexity g 1 : ℝ) ((n - 1 : ℕ) : ℝ) →
      ∀ x ∈ Ioo (0 : ℝ) xCritical,
      (2*(g : ℝ) - 1)*Psi x = (n : ℝ) - 1 →
        realCoeff (graphNumerator P p g d) (n - a₀) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
          K * x^((a₀ : ℤ) - 1) *
            ((graphNumerator P p g d (x : ℂ)).re / markedF P g 1 x) := by
  obtain ⟨K,M,hK,hM,hbound⟩ := actual_product_coefficient_transfer P
  refine ⟨K,M,hK,hM,?_⟩
  intro b g d a₀ n p hp hg ha₀ hsize x hx hsaddle
  rw [graph_coefficient_sum,Finset.sum_div,graph_value_sum,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  exact hbound b g d a₀ n p (fun i => (a i).val) hp (mem_genusAllocations.mp ha)
    hg ha₀ hsize x hx hsaddle

end WP.V5.Stage1.GraphCoefficient
