import Papers.WP.Proof.Combinatorics.V5GraphLabels.PhysicalTerms
import Mathlib.Algebra.Order.Antidiag.Finsupp

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.GraphLabels
open WP.External WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

/-- Actual finite sum over every exterior cusp allocation. Unstable
components are omitted exactly as in the original boundary Taylor series. -/
def labeledGraphAllocation (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) {b c : ℕ} (a p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (h ac kc : Fin c → ℕ) (R : ∀ i, Fin (kc i) → ℝ) : ℝ :=
  ∑ m ∈ Finset.finsuppAntidiag Finset.univ (n-∑ i, ac i),
    if ∀ i, Stable (a i) (p i+m i) then labeledGraphTerm P G g n a p m L h ac kc R else 0

theorem boundary_coefficient_product_unstable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (a p m : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (hs : ¬∀ i, Stable (a i) (p i+m i)) :
    (∏ i, boundaryCoefficient P G (a i) (p i) (L i) (m i))=0 := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp hs
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [boundaryCoefficient,hi,ite_false]

/-- Complete finite cusp allocation sum equals the actual same-G boundary
Taylor coefficient, with exactly n*P^(sigma-k)/prod inherited factorials.
This is a computed coefficient identity; no orbital integration is assumed. -/
theorem actual_labeled_allocation_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n k sigma b c : ℕ) (a p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (h ac kc : Fin c → ℕ) (R : ∀ i, Fin (kc i) → ℝ)
    (hn : 1 ≤ n) (hParent : Stable g n) (ha0 : (∑ i, ac i) ≤ n)
    (hCarrier : ∀ i, Stable (h i) (ac i+kc i))
    (hEuler : (∑ i, (a i : ℤ))+(∑ i, (h i : ℤ))+
      (k : ℤ)-(sigma : ℤ)+1=(g : ℤ)+(b : ℤ)+(c : ℤ))
    (hSlots : (∑ i, (p i : ℤ))=(k : ℤ)-2*(sigma : ℤ))
    (hCarrierSlots : (∑ i, (kc i : ℤ))=(k : ℤ)) :
    labeledGraphAllocation P G g n a p L h ac kc R =
      ((n : ℝ)*(2*Real.pi^2)^((sigma : ℤ)-(k : ℤ))/(∏ i, ((ac i).factorial : ℝ))) *
        normalizedCarrierVolumeProduct P G h ac kc R *
          (PowerSeries.coeff (n-∑ i, ac i) (∏ i, boundarySeries P G (a i) (p i) (L i)) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  classical
  rw [labeledGraphAllocation,PowerSeries.coeff_prod,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [boundarySeries,PowerSeries.coeff_mk]
  by_cases hs : ∀ i, Stable (a i) (p i+m i)
  · rw [ite_eq_left hs]
    have hmSum := (Finset.mem_finsuppAntidiag.mp hm).1
    change (∑ i : Fin b, m i)=n-∑ i, ac i at hmSum
    have hCusps : (∑ i, ((m i) : ℤ))+(∑ i, (ac i : ℤ))=(n : ℤ) := by
      have hnat : (∑ i, m i)+(∑ i, ac i)=n := by rw [hmSum,Nat.sub_add_cancel ha0]
      exact_mod_cast hnat
    exact actual_labeled_term_normalization P G g n k sigma b c a p m L h ac kc R
      hn hParent hs hCarrier hEuler hSlots hCarrierSlots hCusps
  · rw [ite_eq_right hs,boundary_coefficient_product_unstable P G a p m L hs]
    simp only [zero_div,mul_zero]

end WP.V5.Stage1.GraphLabels
