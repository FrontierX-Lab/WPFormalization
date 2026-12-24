import Papers.WP.Proof.Coefficients.V5GraphCoefficient.FiniteGenusSum

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open Set Filter
open scoped BigOperators Topology

/-- The source asymptotic quantifiers for the literal exterior genus-sum
family. In particular the same bound works at approaching-critical saddles. -/
theorem graph_coefficient_transfer_eventually (P : PsiTheory)
    (b d a₀ : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i)
    (gs ns : ℕ → ℕ) (xs : ℕ → ℝ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hx : ∀ᶠ j in atTop, xs j ∈ Ioo (0 : ℝ) xCritical ∧
      (2*(gs j : ℝ) - 1)*Psi (xs j) = (ns j : ℝ) - 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      realCoeff (graphNumerator P p (gs j) d) (ns j - a₀) /
          realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j - 1) ≤
        K * (xs j)^((a₀ : ℤ) - 1) *
          ((graphNumerator P p (gs j) d (xs j : ℂ)).re / markedF P (gs j) 1 (xs j)) := by
  obtain ⟨K,M,hK,hM,hbound⟩ := graph_coefficient_transfer P
  let N : ℕ := Nat.ceil M + a₀ + 2*d + b + 18
  have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
  refine ⟨K,hK,?_⟩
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
    apply le_min
    · exact hceil.trans (by exact_mod_cast hgceil)
    · exact hceil.trans (by exact_mod_cast hnceil)
  exact hbound b (gs j) d a₀ (ns j) p hp hgenus hcut hsize (xs j) hj.1 hj.2

end WP.V5.Stage1.GraphCoefficient
