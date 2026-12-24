import Papers.WP.Proof.Coefficients.V5CompactCapRoot.Terms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.CompactCapRoot
open Set Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.MovingRoot WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph

/-- The ORIGINAL Cauchy coefficient of the actual same-G cap product and
bounded root, with impossible negative extraction equal to zero and the
full signed source power x^(a0-c) retained. -/
def normalizedCapRoot (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (g n a0 c : ℕ) (R : Fin c → ℝ) : ℝ :=
  (if a0≤n then PowerSeries.coeff (n-a0)
    (capProductSeries P G b p L*boundarySeries P G g c R) else 0) /
    ((n : ℝ)^(c-1)*primitiveSaddleX g n^((a0 : ℤ)-(c : ℤ))*
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*parentBoundaryProduct g n R)

/-- Exact finite summand cancellation, including the actual physical root
boundary coefficient and the common parent boundary profile. -/
theorem weighted_term_exact (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (g n a0 c : ℕ) (R : Fin c → ℝ) (j : ℕ)
    (hg : 1≤g) (hn : 2≤n) (hs : a0+j≤n) :
    weightedTerm P G b p L g n a0 c R j =
      PowerSeries.coeff j (capProductSeries P G b p L)*boundaryCoefficient P G g c R (n-a0-j) /
        ((n : ℝ)^(c-1)*primitiveSaddleX g n^((a0 : ℤ)-(c : ℤ))*
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*parentBoundaryProduct g n R) := by
  have hx := (general_planar_saddle_mem g n hg hn).1.ne'
  have hz : primitiveSaddleX g n^(((a0+j : ℕ) : ℤ)-(c : ℤ)) =
      primitiveSaddleX g n^((a0 : ℤ)-(c : ℤ))*primitiveSaddleX g n^j := by
    rw [Nat.cast_add,show (a0 : ℤ)+(j : ℤ)-(c : ℤ)=((a0 : ℤ)-(c : ℤ))+(j : ℤ) by ring,
      zpow_add₀ hx,zpow_natCast]
  simp only [weightedTerm,rootTerm,ite_eq_left hs,normalizedMovingRoot,
    show n-(a0+j)=n-a0-j by omega]
  rw [hz]
  field_simp [hx]

/-- The full finite source extraction equals the actual dominated sum;
the a0>n prefix vanishes on BOTH sides. -/
theorem normalized_cap_root_tsum_identity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (g n a0 c : ℕ) (R : Fin c → ℝ) (hg : 1≤g) (hn : 2≤n) :
    normalizedCapRoot P G b p L g n a0 c R =
      ∑' j : ℕ, weightedTerm P G b p L g n a0 c R j := by
  by_cases hs : a0≤n
  · rw [normalizedCapRoot,ite_eq_left hs,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_div]
    calc
      _ = ∑ j ∈ Finset.range (n-a0+1), weightedTerm P G b p L g n a0 c R j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j≤n-a0 := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
        simpa only [boundarySeries,PowerSeries.coeff_mk] using
          (weighted_term_exact P G b p L g n a0 c R j hg hn (by omega)).symm
      _ = _ := by
        symm
        apply tsum_eq_sum
        intro j hj
        have hj' : ¬a0+j≤n := by
          have : ¬j<n-a0+1 := by simpa only [Finset.mem_range] using hj
          omega
        simp only [weightedTerm,rootTerm,ite_eq_right hj',mul_zero]
  · rw [normalizedCapRoot,ite_eq_right hs,zero_div]
    symm
    have hz : ∀ j, weightedTerm P G b p L g n a0 c R j=0 := by
      intro j
      have hj : ¬a0+j≤n := by omega
      simp only [weightedTerm,rootTerm,ite_eq_right hj,mul_zero]
    simp only [hz,tsum_zero]

end WP.V5.Stage1.CompactCapRoot
