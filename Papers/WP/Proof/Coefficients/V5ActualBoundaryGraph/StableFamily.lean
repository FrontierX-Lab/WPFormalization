import Papers.WP.Proof.Coefficients.V5StableGenusGamma.ActualValue
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Evaluation

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ActualBoundaryGraph
open Set PositiveConvolution WP.External WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

def natGenus (w N : ℕ) (a : Fin w → Fin (N+1)) : Fin w → ℕ := fun i => a i

def stableNatAllocations (w N : ℕ) (p : Fin w → ℕ) : Finset (Fin w → ℕ) :=
  (stableGenusAllocations w N p).image (natGenus w N)

lemma natGenus_injective (w N : ℕ) : Function.Injective (natGenus w N) := by
  intro a b hab
  funext i
  apply Fin.ext
  exact congrFun hab i

def stableBoundarySeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (w N : ℕ) (p : Fin w → ℕ) (L : ∀ i, Fin (p i) → ℝ) : PowerSeries ℝ :=
  allocatedBoundarySeries P G p L (stableNatAllocations w N p)

def stableBoundaryValue (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (w N : ℕ) (p : Fin w → ℕ) (L : ∀ i, Fin (p i) → ℝ) (x : ℝ) : ℝ :=
  allocatedBoundaryValue P G p L (stableNatAllocations w N p) x

lemma stable_boundary_series_literal (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (w N : ℕ) (p : Fin w → ℕ) (L : ∀ i, Fin (p i) → ℝ) :
    stableBoundarySeries P G w N p L =
      ∑ a ∈ stableGenusAllocations w N p, ∏ i, boundarySeries P G (a i) (p i) (L i) := by
  unfold stableBoundarySeries allocatedBoundarySeries stableNatAllocations
  rw [Finset.sum_image (fun a _ b _ h => natGenus_injective w N h)]
  rfl

lemma exterior_product_real (P : PsiTheory) (w N : ℕ) (p : Fin w → ℕ)
    (a : Fin w → Fin (N+1)) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    (exteriorProduct P p (natGenus w N a) (x : ℂ)).re = ∏ i, markedF P (a i) (p i) x := by
  have he : exteriorProduct P p (natGenus w N a) (x : ℂ) =
      Complex.ofReal (∏ i, markedF P (a i) (p i) x) := by
    unfold exteriorProduct
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im,natGenus] using Phi_iteratedDeriv_real P (a i) (p i) x
        (by simpa only [abs_of_nonneg hx.1] using hx.2)
  rw [he,Complex.ofReal_re]

lemma stable_numeric_value_identification (P : PsiTheory) (w N : ℕ) (p : Fin w → ℕ)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    (allocatedCuspNumerator P p (stableNatAllocations w N p) (x : ℂ)).re =
      stableGenusValue P w N p x := by
  rw [allocated_cusp_value]
  unfold stableNatAllocations stableGenusValue
  rw [Finset.sum_image (fun a _ b _ h => natGenus_injective w N h)]
  apply Finset.sum_congr rfl
  intro a _
  exact exterior_product_real P w N p a x hx

/-- Actual bounded-boundary WP series and the original Phi genus sum share
one realization and one exact coefficient normalization. -/
theorem stable_boundary_value_sandwich (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (w N : ℕ) (p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i)
    (L : ∀ i, Fin (p i) → ℝ) (hL : ∀ i t, 0 ≤ L i t)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    0 ≤ stableBoundaryValue P G w N p L x ∧
      stableGenusValue P w N p x ≤ stableBoundaryValue P G w N p L x ∧
      stableBoundaryValue P G w N p L x ≤ graphBoundaryBudget p L * stableGenusValue P w N p x := by
  have h := allocated_boundary_value_sandwich P G p L (stableNatAllocations w N p) hp hL x hx
  rw [stable_numeric_value_identification P w N p x hx] at h
  exact h

end WP.V5.Stage1.ActualBoundaryGraph
