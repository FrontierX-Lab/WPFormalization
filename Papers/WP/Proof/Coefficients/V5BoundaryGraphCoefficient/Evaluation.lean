import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.AllocatedSandwich

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open Set WP.External
open scoped BigOperators

lemma graph_budget_positive {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) :
    0 < graphBoundaryBudget p L := by
  exact Finset.prod_pos (fun i _ => Real.exp_pos _)

lemma allocated_boundary_summable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (A : Finset (Fin b → ℕ))
    (hp : ∀ i, 1 ≤ p i) (hL : ∀ i t, 0 ≤ L i t) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    Summable (fun n => PowerSeries.coeff n (allocatedBoundarySeries P G p L A) * x^n) := by
  have hm := (allocated_cusp_real_hasSum P p A x hx).summable.mul_left (graphBoundaryBudget p L)
  apply Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (allocated_boundary_sandwich P G p L A hp hL n).1 (pow_nonneg hx.1 n)) ?_ hm
  intro n
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (allocated_boundary_sandwich P G p L A hp hL n).2.2 (pow_nonneg hx.1 n)

/-- The real evaluation is a convergent sum of the actual formal coefficients.
No independently chosen value function is used. -/
lemma allocated_boundary_hasSum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (A : Finset (Fin b → ℕ))
    (hp : ∀ i, 1 ≤ p i) (hL : ∀ i t, 0 ≤ L i t) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun n => PowerSeries.coeff n (allocatedBoundarySeries P G p L A) * x^n)
      (allocatedBoundaryValue P G p L A x) :=
  (allocated_boundary_summable P G p L A hp hL x hx).hasSum

lemma allocated_boundary_value_sandwich (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (A : Finset (Fin b → ℕ))
    (hp : ∀ i, 1 ≤ p i) (hL : ∀ i t, 0 ≤ L i t) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    0 ≤ allocatedBoundaryValue P G p L A x ∧
    (allocatedCuspNumerator P p A (x : ℂ)).re ≤ allocatedBoundaryValue P G p L A x ∧
    allocatedBoundaryValue P G p L A x ≤
      graphBoundaryBudget p L * (allocatedCuspNumerator P p A (x : ℂ)).re := by
  have hc := allocated_cusp_real_hasSum P p A x hx
  have hg := allocated_boundary_summable P G p L A hp hL x hx
  have hm := hc.mul_left (graphBoundaryBudget p L)
  refine ⟨tsum_nonneg (fun n =>
    mul_nonneg (allocated_boundary_sandwich P G p L A hp hL n).1 (pow_nonneg hx.1 n)),?_,?_⟩
  · rw [←hc.tsum_eq]
    exact hc.summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right
      (allocated_boundary_sandwich P G p L A hp hL n).2.1 (pow_nonneg hx.1 n)) hg
  · change (∑' n, PowerSeries.coeff n (allocatedBoundarySeries P G p L A) * x^n) ≤ _
    rw [←hm.tsum_eq]
    have hupper (n : ℕ) : PowerSeries.coeff n (allocatedBoundarySeries P G p L A) * x^n ≤
        graphBoundaryBudget p L * (realCoeff (allocatedCuspNumerator P p A) n * x^n) := by
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_right (allocated_boundary_sandwich P G p L A hp hL n).2.2 (pow_nonneg hx.1 n))
    exact hg.tsum_le_tsum hupper hm.summable

end WP.V5.Stage1.BoundaryGraph
