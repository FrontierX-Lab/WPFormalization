import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.SingleMajorant
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.CoefficientOrder
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.RealTaylor
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.FiniteGenusSum

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open Set WP.External WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

lemma boundary_product_sandwich (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p a : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (hp : ∀ i, 1 ≤ p i) (hL : ∀ i t, 0 ≤ L i t) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (∏ i, boundarySeries P G (a i) (p i) (L i)) ∧
    realCoeff (exteriorProduct P p a) n ≤
      PowerSeries.coeff n (∏ i, boundarySeries P G (a i) (p i) (L i)) ∧
    PowerSeries.coeff n (∏ i, boundarySeries P G (a i) (p i) (L i)) ≤
      graphBoundaryBudget p L * realCoeff (exteriorProduct P p a) n := by
  have hA (i : Fin b) (_hi : i ∈ (Finset.univ : Finset (Fin b))) (j : ℕ) :
      0 ≤ PowerSeries.coeff j (boundarySeries P G (a i) (p i) (L i)) := by
    simpa only [boundarySeries,PowerSeries.coeff_mk] using
      (boundary_coefficient_sandwich P G (a i) (p i) (hp i) (L i) (hL i) j).1
  have hB (i : Fin b) (_hi : i ∈ (Finset.univ : Finset (Fin b))) (j : ℕ) :
      0 ≤ PowerSeries.coeff j (cuspSeries P (a i) (p i)) := by
    simpa only [cuspSeries,PowerSeries.coeff_mk] using
      ((marked_positiveJets P (a i) (p i) (hp i)).coefficient_nonneg j).1
  have hlo (i : Fin b) (_hi : i ∈ (Finset.univ : Finset (Fin b))) (j : ℕ) :
      PowerSeries.coeff j (cuspSeries P (a i) (p i)) ≤
        PowerSeries.coeff j (boundarySeries P G (a i) (p i) (L i)) := by
    simpa only [cuspSeries,boundarySeries,PowerSeries.coeff_mk] using
      (boundary_coefficient_sandwich P G (a i) (p i) (hp i) (L i) (hL i) j).2.1
  have hup (i : Fin b) (_hi : i ∈ (Finset.univ : Finset (Fin b))) (j : ℕ) :
      PowerSeries.coeff j (boundarySeries P G (a i) (p i) (L i)) ≤
        boundaryBudget (L i) * PowerSeries.coeff j (cuspSeries P (a i) (p i)) := by
    simpa only [cuspSeries,boundarySeries,PowerSeries.coeff_mk] using
      (boundary_coefficient_sandwich P G (a i) (p i) (hp i) (L i) (hL i) j).2.2
  refine ⟨coeff_prod_nonnegative Finset.univ _ hA n,?_,?_⟩
  · simpa only [cusp_product_coefficient P p a hp] using
      coeff_prod_mono Finset.univ _ _ hB hA hlo n
  · simpa only [cusp_product_coefficient P p a hp,graphBoundaryBudget] using
      coeff_prod_majorant Finset.univ _ _ (fun i => boundaryBudget (L i))
        (fun i _ => (Real.exp_pos _).le) hA hB hup n

lemma boundary_graph_sandwich (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (hp : ∀ i, 1 ≤ p i) (hL : ∀ i t, 0 ≤ L i t) (g d n : ℕ) :
    0 ≤ PowerSeries.coeff n (boundaryGraphSeries P G p L g d) ∧
    realCoeff (graphNumerator P p g d) n ≤ PowerSeries.coeff n (boundaryGraphSeries P G p L g d) ∧
    PowerSeries.coeff n (boundaryGraphSeries P G p L g d) ≤
      graphBoundaryBudget p L * realCoeff (graphNumerator P p g d) n := by
  rw [boundaryGraphSeries,map_sum,graph_coefficient_sum,Finset.mul_sum]
  refine ⟨Finset.sum_nonneg (fun a _ =>
    (boundary_product_sandwich P G p (fun i => (a i).val) L hp hL n).1),?_,?_⟩
  · exact Finset.sum_le_sum (fun a _ =>
      (boundary_product_sandwich P G p (fun i => (a i).val) L hp hL n).2.1)
  · exact Finset.sum_le_sum (fun a _ =>
      (boundary_product_sandwich P G p (fun i => (a i).val) L hp hL n).2.2)

end WP.V5.Stage1.BoundaryGraph
