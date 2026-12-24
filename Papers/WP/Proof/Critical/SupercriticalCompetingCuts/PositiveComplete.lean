import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Summation

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP WP.V5.DenseGeometry

/-- All positive ranks; Euler automatically kills inadmissible genera.
N is arbitrary, so no hidden fixed-r or fixed-cusp truncation is used. -/
def allPositiveIntegralBound (P : PsiTheory) (g n N : ℕ) (u : ℝ) : ℝ :=
  ∑ t ∈ Finset.range N, positiveRankIntegralBound P g n (t+1) u

/-- Original two-positive-genus integral bound summed over ALL genus pairs,
ALL cusp allocations and ALL cut ranks. The constants precede g,n,u and the
rank cutoff; taking N=g+1 includes every Euler-admissible connected cut. -/
theorem all_positive_genus_integrals_uniform (P : PsiTheory) (M : ℝ) (hM : 0 < M) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∃ g₀ n₀ : ℕ, 2 ≤ g₀ ∧ 2 ≤ n₀ ∧ ∀ g n : ℕ,
      g₀ ≤ g → n₀ ≤ n → (n:ℝ) ≤ M*(g:ℝ) →
      ∀ u ∈ Icc (0:ℝ) u₀, ∀ N : ℕ,
        allPositiveIntegralBound P g n N u ≤ C*u^2/(g:ℝ) := by
  obtain ⟨D,E,u₀,hD,hE,hu₀,hu1,g₀,n₀,hg₀,hn₀,hbound⟩ :=
    positive_rank_integral_uniform P M hM
  let C : ℝ := E*D*Real.exp D
  have hC : 0 < C := by dsimp [C];positivity
  refine ⟨C,u₀,hC,hu₀,hu1,g₀,n₀,hg₀,hn₀,?_⟩
  intro g n hg hn hng u hu N
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hu2 : u^2 ≤ 1 := by
    have h := hu.2.trans hu1
    nlinarith [hu.1]
  have hA : D*u^2 ≤ D := by nlinarith
  calc
    _ ≤ ∑ t ∈ Finset.range N, E*(D*u^2)^(t+1)/((t+1).factorial:ℝ)/(g:ℝ) :=
      Finset.sum_le_sum (fun t _ => hbound g n hg hn hng (t+1) (by omega) u hu)
    _ = E/(g:ℝ) * ∑ t ∈ Finset.range N, (D*u^2)^(t+1)/((t+1).factorial:ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _ht
      ring
    _ ≤ E/(g:ℝ) * ((D*u^2)*Real.exp D) :=
      mul_le_mul_of_nonneg_left
        (positive_rank_exponential_sum D (D*u^2) hD.le (by positivity) hA N) (by positivity)
    _ = _ := by dsimp [C];ring

end WP.V5.CompetingCuts
