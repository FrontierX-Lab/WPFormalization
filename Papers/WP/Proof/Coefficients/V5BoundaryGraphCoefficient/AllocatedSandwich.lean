import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ProductSandwich
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.AllocatedNumeric

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open WP.External
open scoped BigOperators

lemma allocated_boundary_sandwich (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (A : Finset (Fin b → ℕ))
    (hp : ∀ i, 1 ≤ p i) (hL : ∀ i t, 0 ≤ L i t) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (allocatedBoundarySeries P G p L A) ∧
    realCoeff (allocatedCuspNumerator P p A) n ≤ PowerSeries.coeff n (allocatedBoundarySeries P G p L A) ∧
    PowerSeries.coeff n (allocatedBoundarySeries P G p L A) ≤
      graphBoundaryBudget p L * realCoeff (allocatedCuspNumerator P p A) n := by
  rw [allocatedBoundarySeries,map_sum,allocated_cusp_coefficient,Finset.mul_sum]
  refine ⟨Finset.sum_nonneg (fun a _ => (boundary_product_sandwich P G p a L hp hL n).1),?_,?_⟩
  · exact Finset.sum_le_sum (fun a _ => (boundary_product_sandwich P G p a L hp hL n).2.1)
  · exact Finset.sum_le_sum (fun a _ => (boundary_product_sandwich P G p a L hp hL n).2.2)

end WP.V5.Stage1.BoundaryGraph
