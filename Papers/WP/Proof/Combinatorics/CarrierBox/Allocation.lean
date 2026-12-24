import Papers.WP.Proof.Combinatorics.CarrierBox.Product
import Papers.WP.Proof.Combinatorics.V5GraphLabels.GenusSum
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.CoefficientOrder

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CarrierBox
open WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.GraphLabels WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

theorem actual_boundary_coefficient_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (a p : ℕ) (L : Fin p → ℝ) (j : ℕ) :
    0 ≤ boundaryCoefficient P G a p L j := by
  unfold boundaryCoefficient
  split_ifs
  · unfold wpVolume
    positivity
  · exact le_refl 0

/-- This positivity uses the actual finite boundary volumes, also for p=0,
and makes no marked-jet positivity or closed-volume positivity assumption. -/
theorem actual_allocated_coefficient_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (A : Finset (Fin b → ℕ)) (j : ℕ) :
    0 ≤ PowerSeries.coeff j (allocatedBoundarySeries P G p L A) := by
  rw [allocatedBoundarySeries,map_sum]
  apply Finset.sum_nonneg
  intro a _
  apply coeff_prod_nonnegative Finset.univ _ _ j
  intro i _ m
  simpa only [boundarySeries,PowerSeries.coeff_mk] using
    actual_boundary_coefficient_nonneg P G (a i) (p i) (L i) m

/-- The fixed actual distinguished volumes can be removed from the COMPLETE
finite exterior genus/cusp sum at the explicit box constant. The source
prefactor, signed P-power and all allocation ranges remain literal. -/
theorem actual_labeled_genus_sum_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n k sigma b c : ℕ) (A : Finset (Fin b → ℕ)) (p : Fin b → ℕ)
    (L : ∀ i, Fin (p i) → ℝ) (h ac kc : Fin c → ℕ) (R : ∀ i, Fin (kc i) → ℝ)
    (hn : 1 ≤ n) (hParent : Stable g n) (ha0 : (∑ i, ac i) ≤ n)
    (hCarrier : ∀ i, Stable (h i) (ac i+kc i))
    (hEuler : ∀ a ∈ A, (∑ i, (a i : ℤ))+(∑ i, (h i : ℤ))+
      (k : ℤ)-(sigma : ℤ)+1=(g : ℤ)+(b : ℤ)+(c : ℤ))
    (hSlots : (∑ i, (p i : ℤ))=(k : ℤ)-2*(sigma : ℤ))
    (hCarrierSlots : (∑ i, (kc i : ℤ))=(k : ℤ))
    (L0 : ℝ) (hL0 : 0 ≤ L0) (hR : ∀ i t, R i t ∈ Set.Icc (0 : ℝ) L0) :
    0 ≤ labeledGraphGenusSum P G g n A p L h ac kc R ∧
      labeledGraphGenusSum P G g n A p L h ac kc R ≤
        ((n : ℝ)*(2*Real.pi^2)^((sigma : ℤ)-(k : ℤ))/(∏ i, ((ac i).factorial : ℝ))) *
          carrierBoxConstant P G h ac kc L0 *
          (PowerSeries.coeff (n-∑ i, ac i) (allocatedBoundarySeries P G p L A) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  have hbox := normalized_carrier_box_bound P G h ac kc hCarrier L0 hL0 R hR
  have hparent : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
    rw [parent_coefficient_geometric P G g n hn hParent]
    exact div_pos (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn)
      (by positivity)
  have hratio := div_nonneg
    (actual_allocated_coefficient_nonneg P G p L A (n-∑ i, ac i)) hparent.le
  have hfactor : 0 ≤ (n : ℝ)*(2*Real.pi^2)^((sigma : ℤ)-(k : ℤ))/
      (∏ i, ((ac i).factorial : ℝ)) := by positivity
  rw [actual_labeled_genus_sum_coefficient P G g n k sigma b c A p L h ac kc R
    hn hParent ha0 hCarrier hEuler hSlots hCarrierSlots]
  exact ⟨mul_nonneg (mul_nonneg hfactor hbox.1) hratio,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbox.2 hfactor) hratio⟩

end WP.V5.Stage1.CarrierBox
