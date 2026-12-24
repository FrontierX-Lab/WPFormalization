import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LengthBox

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open Set Filter WP.External
open scoped BigOperators Topology

/-- Boundary lengths may vary throughout the fixed box and the finite genus
allocations may vary with g. One constant works along every original saddle,
including the cusp-dominated endpoint, without an approach-rate hypothesis. -/
theorem boundary_graph_coefficient_transfer_eventually (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (b d a₀ : ℕ) (p : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (gs ns : ℕ → ℕ) (xs : ℕ → ℝ) (Ls : ℕ → ∀ i, Fin (p i) → ℝ)
    (As : ℕ → Finset (Fin b → ℕ))
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hL : ∀ j i t, Ls j i t ∈ Icc (0 : ℝ) L₀)
    (hA : ∀ j, ∀ a ∈ As j, ∑ i, a i = gs j - d)
    (hx : ∀ᶠ j in atTop, xs j ∈ Ioo (0 : ℝ) xCritical ∧
      (2*(gs j : ℝ) - 1)*Psi (xs j) = (ns j : ℝ) - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      PowerSeries.coeff (ns j - a₀) (allocatedBoundarySeries P G p (Ls j) (As j)) /
          realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j - 1) ≤
        C * (xs j)^((a₀ : ℤ) - 1) *
          (allocatedBoundaryValue P G p (Ls j) (As j) (xs j) / markedF P (gs j) 1 (xs j)) := by
  obtain ⟨C,M,hC,hM,hbound⟩ := boundary_graph_coefficient_transfer_box P G b p hp L₀ hL₀
  let N : ℕ := Nat.ceil M + a₀ + 2*d + b + 18
  have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
  refine ⟨C,hC,?_⟩
  filter_upwards [hx,hg.eventually (eventually_ge_atTop N),hn.eventually (eventually_ge_atTop N)]
    with j hj hgj hnj
  have hgenus : 2*d + b + 16 ≤ gs j := by dsimp [N] at hgj;omega
  have hcut : a₀ ≤ ns j := by dsimp [N] at hnj;omega
  have hgceil : Nat.ceil M ≤ complexity (gs j) 1 := by
    dsimp [N] at hgj
    unfold complexity
    omega
  have hnceil : Nat.ceil M ≤ ns j - 1 := by dsimp [N] at hnj;omega
  have hsize : M ≤ min (complexity (gs j) 1 : ℝ) ((ns j - 1 : ℕ) : ℝ) := by
    exact le_min (hceil.trans (by exact_mod_cast hgceil)) (hceil.trans (by exact_mod_cast hnceil))
  exact hbound (gs j) d a₀ (ns j) (Ls j) (As j) (hL j) (hA j)
    hgenus hcut hsize (xs j) hj.1 hj.2

end WP.V5.Stage1.BoundaryGraph
