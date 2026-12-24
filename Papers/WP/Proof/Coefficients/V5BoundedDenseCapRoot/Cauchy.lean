import Papers.WP.Proof.Coefficients.V5BoundedDenseCapRoot.WeightedTerms

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundedCapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.External
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open scoped Topology BigOperators

/-- Every factor is an actual WP boundary series from the SAME G. -/
def boundedCapRootSeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g c : ℕ) (R : Fin c → ℝ) : PowerSeries ℝ :=
  capProductSeries P G b p L * boundarySeries P G g c R

def boundedCapRootError (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (g n a0 c : ℕ) (R : Fin c → ℝ) : ℝ :=
  PowerSeries.coeff (n-a0) (boundedCapRootSeries P G b p L g c R) /
    ((n : ℝ)^(c-1)*primitiveSaddleX g n ^ ((a0 : ℤ)-(c : ℤ))*
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*criticalBoundaryProduct R) -
    capProductValue P G b p L xCritical

theorem bounded_weighted_term_exact (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g n a0 c : ℕ) (R : Fin c → ℝ)
    (j : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) (hj : j ≤ n-a0) :
    boundedWeightedTerm P G b p L g n a0 c R j =
      PowerSeries.coeff j (capProductSeries P G b p L)*boundaryCoefficient P G g c R (n-a0-j) /
        ((n : ℝ)^(c-1)*primitiveSaddleX g n ^ ((a0 : ℤ)-(c : ℤ))*
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*criticalBoundaryProduct R) := by
  have hx := (general_planar_saddle_mem g n hg hn).1.ne'
  have hp : primitiveSaddleX g n ^ ((a0 : ℤ)+(j : ℤ)-(c : ℤ)) =
      primitiveSaddleX g n ^ ((a0 : ℤ)-(c : ℤ))*primitiveSaddleX g n ^ j := by
    rw [show (a0 : ℤ)+(j : ℤ)-(c : ℤ) = ((a0 : ℤ)-(c : ℤ))+(j : ℤ) by ring,
      zpow_add₀ hx,zpow_natCast]
  simp only [boundedWeightedTerm,boundedRootTerm,hj,ite_true]
  rw [hp]
  field_simp [hx]

theorem bounded_coefficient_tsum_identity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g n a0 c : ℕ) (R : Fin c → ℝ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) :
    PowerSeries.coeff (n-a0) (boundedCapRootSeries P G b p L g c R) /
      ((n : ℝ)^(c-1)*primitiveSaddleX g n ^ ((a0 : ℤ)-(c : ℤ))*
        realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*criticalBoundaryProduct R) =
      ∑' j : ℕ, boundedWeightedTerm P G b p L g n a0 c R j := by
  rw [boundedCapRootSeries,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_div]
  calc
    _ = ∑ j ∈ Finset.range (n-a0+1), boundedWeightedTerm P G b p L g n a0 c R j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≤ n-a0 := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
      simpa only [boundarySeries,PowerSeries.coeff_mk] using
        (bounded_weighted_term_exact P G b p L g n a0 c R j hg hn hji).symm
    _ = _ := by
      symm
      apply tsum_eq_sum
      intro j hj
      have hji : ¬j ≤ n-a0 := by simpa only [Finset.mem_range,not_lt,Nat.lt_succ_iff] using hj
      simp only [boundedWeightedTerm,boundedRootTerm,hji,ite_false,mul_zero]

end WP.V5.Stage1.BoundedCapRoot
