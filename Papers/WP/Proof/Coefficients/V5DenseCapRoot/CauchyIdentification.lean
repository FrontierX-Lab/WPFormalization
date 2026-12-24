import Papers.WP.Proof.Coefficients.V5DenseCapRoot.DominatedLimit

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.External
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.SignedParentShift
open scoped Topology BigOperators

/-- The actual same-G cap product times the actual marked root Taylor series. -/
def capRootSeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g c : ℕ) : PowerSeries ℝ :=
  capProductSeries P G b p L * cuspSeries P g c

theorem weighted_cap_root_term_exact (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g n a0 c j : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) (hj : j ≤ n-a0) :
    weightedCapRootTerm P G b p L g n a0 c j =
      PowerSeries.coeff j (capProductSeries P G b p L) *
        realCoeff (iteratedDeriv c (Phi P g)) (n-a0-j) /
          ((n : ℝ)^(c-1)*primitiveSaddleX g n ^ ((a0 : ℤ)-(c : ℤ))*
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  have hx := (general_planar_saddle_mem g n hg hn).1.ne'
  have hp : primitiveSaddleX g n ^ ((a0 : ℤ)+(j : ℤ)-(c : ℤ)) =
      primitiveSaddleX g n ^ ((a0 : ℤ)-(c : ℤ))*primitiveSaddleX g n ^ j := by
    rw [show (a0 : ℤ)+(j : ℤ)-(c : ℤ) = ((a0 : ℤ)-(c : ℤ))+(j : ℤ) by ring,
      zpow_add₀ hx,zpow_natCast]
  simp only [weightedCapRootTerm,rootCoefficientTerm,hj,ite_true]
  rw [hp]
  field_simp [hx]

/-- The finite Cauchy coefficient is exactly the dominated summation already
proved, with its full source x^(a0-c) and n^(c-1) normalization. -/
theorem cap_root_coefficient_tsum_identity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g n a0 c : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) :
    PowerSeries.coeff (n-a0) (capRootSeries P G b p L g c) /
        ((n : ℝ)^(c-1)*primitiveSaddleX g n ^ ((a0 : ℤ)-(c : ℤ))*
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) =
      ∑' j : ℕ, weightedCapRootTerm P G b p L g n a0 c j := by
  rw [capRootSeries,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_div]
  calc
    _ = ∑ j ∈ Finset.range (n-a0+1), weightedCapRootTerm P G b p L g n a0 c j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≤ n-a0 := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
      simpa only [cuspSeries,PowerSeries.coeff_mk] using
        (weighted_cap_root_term_exact P G b p L g n a0 c j hg hn hji).symm
    _ = _ := by
      symm
      apply tsum_eq_sum
      intro j hj
      have hji : ¬j ≤ n-a0 := by simpa only [Finset.mem_range,not_lt,Nat.lt_succ_iff] using hj
      simp only [weightedCapRootTerm,rootCoefficientTerm,hji,ite_false,mul_zero]

/-- Actual cap-tail factorization for the one- and two-mark leading root,
including a0<c. All cap coefficients/critical values are from the same G. -/
theorem actual_cap_root_coefficient_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, L i t ∈ Icc (0 : ℝ) L0)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a0 c : ℕ) (hc : c=1 ∨ c=2) :
    Tendsto (fun g => PowerSeries.coeff (n g-a0) (capRootSeries P G b p L g c) /
        ((n g : ℝ)^(c-1)*primitiveSaddleX g (n g) ^ ((a0 : ℤ)-(c : ℤ))*
          realCoeff (iteratedDeriv 1 (Phi P g)) (n g-1)))
      atTop (𝓝 (capProductValue P G b p L xCritical)) := by
  apply (actual_cap_root_tsum_limit P G b p hp hp2 L0 hL0 L hL n hn a0 c hc).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hng
  exact (cap_root_coefficient_tsum_identity P G b p L g (n g) a0 c hg hng).symm

end WP.V5.Stage1.CapRoot
