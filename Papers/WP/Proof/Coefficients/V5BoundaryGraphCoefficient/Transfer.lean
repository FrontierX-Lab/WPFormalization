import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Evaluation

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open Set WP.External WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- Actual WP bounded-boundary coefficient transfer for every finite source
Euler genus allocation. Boundary values and coefficients are derived from the
same G, and the only explicit length cost is the proved exponential budget. -/
theorem boundary_graph_coefficient_transfer (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧
      ∀ (b g d a₀ n : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (A : Finset (Fin b → ℕ)),
      (∀ i, 1 ≤ p i) → (∀ i t, 0 ≤ L i t) → (∀ a ∈ A, ∑ i, a i = g - d) →
      2*d + b + 16 ≤ g → a₀ ≤ n → M ≤ min (complexity g 1 : ℝ) ((n - 1 : ℕ) : ℝ) →
      ∀ x ∈ Ioo (0 : ℝ) xCritical,
      (2*(g : ℝ) - 1)*Psi x = (n : ℝ) - 1 →
        PowerSeries.coeff (n - a₀) (allocatedBoundarySeries P G p L A) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
          K * graphBoundaryBudget p L * x^((a₀ : ℤ) - 1) *
            (allocatedBoundaryValue P G p L A x / markedF P g 1 x) := by
  obtain ⟨K,M,hK,hM,hbound⟩ := allocated_cusp_transfer P
  refine ⟨K,M,hK,hM,?_⟩
  intro b g d a₀ n p L A hp hL hA hg ha₀ hsize x hx hsaddle
  have hD : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) :=
    marked_coefficient_pos P g 1 (n - 1) (by norm_num) (by unfold Stable;omega)
  have hF : 0 < markedF P g 1 x := marked_real_positive P g 1 (by norm_num) x hx
  have hE := graph_budget_positive p L
  have hcoeff := allocated_boundary_sandwich P G p L A hp hL (n - a₀)
  have hvalue := allocated_boundary_value_sandwich P G p L A hp hL x ⟨hx.1.le,hx.2⟩
  calc
    _ ≤ graphBoundaryBudget p L *
        (realCoeff (allocatedCuspNumerator P p A) (n - a₀) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) := by
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hcoeff.2.2 hD.le
    _ ≤ graphBoundaryBudget p L * (K*x^((a₀ : ℤ) - 1) *
        ((allocatedCuspNumerator P p A (x : ℂ)).re / markedF P g 1 x)) :=
      mul_le_mul_of_nonneg_left (hbound b g d a₀ n p A hp hA hg ha₀ hsize x hx hsaddle) hE.le
    _ ≤ graphBoundaryBudget p L * (K*x^((a₀ : ℤ) - 1) *
        (allocatedBoundaryValue P G p L A x / markedF P g 1 x)) := by
      apply mul_le_mul_of_nonneg_left ?_ hE.le
      apply mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK.le (zpow_nonneg hx.1.le _))
      exact div_le_div_of_nonneg_right hvalue.2.1 hF.le
    _ = _ := by ring

end WP.V5.Stage1.BoundaryGraph
