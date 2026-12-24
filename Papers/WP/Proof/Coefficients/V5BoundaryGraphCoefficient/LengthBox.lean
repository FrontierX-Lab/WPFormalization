import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Transfer

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open Set WP.External WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

lemma graph_budget_eq_exp {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) :
    graphBoundaryBudget p L = Real.exp ((∑ i, ∑ t, L i t)/2) := by
  rw [graphBoundaryBudget]
  simp only [boundaryBudget]
  rw [←Real.exp_sum,←Finset.sum_div]

lemma graph_budget_length_box {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (L₀ : ℝ) (hL : ∀ i t, L i t ≤ L₀) :
    graphBoundaryBudget p L ≤ Real.exp ((((∑ i, p i : ℕ) : ℝ)*L₀)/2) := by
  rw [graph_budget_eq_exp]
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ ∑ i, (p i : ℝ)*L₀ := by
      apply Finset.sum_le_sum
      intro i _
      simpa using Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ : Finset (Fin (p i)))) => hL i t)
    _ = ((∑ i, p i : ℕ) : ℝ)*L₀ := by
      rw [←Finset.sum_mul]
      norm_cast

/-- One coefficient-transfer constant works on the complete fixed boundary
length box. There is no compact subinterval restriction on the parent saddle. -/
theorem boundary_graph_coefficient_transfer_box (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (b : ℕ) (p : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      ∀ (g d a₀ n : ℕ) (L : ∀ i, Fin (p i) → ℝ) (A : Finset (Fin b → ℕ)),
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) → (∀ a ∈ A, ∑ i, a i = g - d) →
      2*d + b + 16 ≤ g → a₀ ≤ n → M ≤ min (complexity g 1 : ℝ) ((n - 1 : ℕ) : ℝ) →
      ∀ x ∈ Ioo (0 : ℝ) xCritical,
      (2*(g : ℝ) - 1)*Psi x = (n : ℝ) - 1 →
        PowerSeries.coeff (n - a₀) (allocatedBoundarySeries P G p L A) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
          C * x^((a₀ : ℤ) - 1) * (allocatedBoundaryValue P G p L A x / markedF P g 1 x) := by
  have _ := hL₀
  obtain ⟨K,M,hK,hM,hbound⟩ := boundary_graph_coefficient_transfer P G
  let E : ℝ := Real.exp ((((∑ i, p i : ℕ) : ℝ)*L₀)/2)
  refine ⟨K*E,M,mul_pos hK (Real.exp_pos _),hM,?_⟩
  intro g d a₀ n L A hL hA hg ha₀ hsize x hx hsaddle
  have hLn (i) (t) := (hL i t).1
  have hE := graph_budget_length_box p L L₀ (fun i t => (hL i t).2)
  have hF : 0 < markedF P g 1 x := marked_real_positive P g 1 (by norm_num) x hx
  have hvalue := (allocated_boundary_value_sandwich P G p L A hp hLn x ⟨hx.1.le,hx.2⟩).1
  apply (hbound b g d a₀ n p L A hp hLn hA hg ha₀ hsize x hx hsaddle).trans
  apply mul_le_mul_of_nonneg_right ?_ (div_nonneg hvalue hF.le)
  apply mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hx.1.le _)
  exact mul_le_mul_of_nonneg_left hE hK.le

end WP.V5.Stage1.BoundaryGraph
