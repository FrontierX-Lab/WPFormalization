import Papers.WP.Proof.Combinatorics.V5GraphLabels.CuspAllocations
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.AllocatedDefinitions

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.GraphLabels
open WP.External WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

def labeledGraphGenusSum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) {b c : ℕ} (A : Finset (Fin b → ℕ)) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (h ac kc : Fin c → ℕ) (R : ∀ i, Fin (kc i) → ℝ) : ℝ :=
  ∑ a ∈ A, labeledGraphAllocation P G g n a p L h ac kc R

/-- All genus and cusp allocations are summed on the same actual WP
boundary series. The prefactor is exactly the source n*P^(sigma-k)/prod a0!;
no individual-class/cut/orbital identity is part of the input or conclusion. -/
theorem actual_labeled_genus_sum_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n k sigma b c : ℕ) (A : Finset (Fin b → ℕ)) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (h ac kc : Fin c → ℕ) (R : ∀ i, Fin (kc i) → ℝ)
    (hn : 1 ≤ n) (hParent : Stable g n) (ha0 : (∑ i, ac i) ≤ n)
    (hCarrier : ∀ i, Stable (h i) (ac i+kc i))
    (hEuler : ∀ a ∈ A, (∑ i, (a i : ℤ))+(∑ i, (h i : ℤ))+
      (k : ℤ)-(sigma : ℤ)+1=(g : ℤ)+(b : ℤ)+(c : ℤ))
    (hSlots : (∑ i, (p i : ℤ))=(k : ℤ)-2*(sigma : ℤ))
    (hCarrierSlots : (∑ i, (kc i : ℤ))=(k : ℤ)) :
    labeledGraphGenusSum P G g n A p L h ac kc R =
      ((n : ℝ)*(2*Real.pi^2)^((sigma : ℤ)-(k : ℤ))/(∏ i, ((ac i).factorial : ℝ))) *
        normalizedCarrierVolumeProduct P G h ac kc R *
          (PowerSeries.coeff (n-∑ i, ac i) (allocatedBoundarySeries P G p L A) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  rw [labeledGraphGenusSum,allocatedBoundarySeries,map_sum,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact actual_labeled_allocation_coefficient P G g n k sigma b c a p L h ac kc R
    hn hParent ha0 hCarrier (hEuler a ha) hSlots hCarrierSlots

end WP.V5.Stage1.GraphLabels
