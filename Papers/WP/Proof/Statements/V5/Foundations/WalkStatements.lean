import Papers.WP.Proof.Comparison.V5Foundations.ActualSourceBirthDeath
import Papers.WP.Proof.Comparison.V5Foundations.ActualLogarithmicBarrier
import Papers.WP.Proof.Comparison.V5Foundations.ActualRecordGrowth
import Papers.WP.Proof.Comparison.V5Foundations.ActualComparisonWalk
import Papers.WP.Proof.Comparison.LowerProof
import Papers.WP.Proof.Comparison.UpperProof
import Papers.WP.Proof.Comparison.ClippedMaxima

/-! The original finite comparison walk and missing v5 statement components.
These finite sums define the actual recursion transition system; no conclusion
of the paper is stored as a structure field. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Set Filter
open scoped BigOperators Topology

local instance (x : ComparisonState) : Decidable x.terminal := Classical.propDecidable _

/-- The source state includes both the closed parameter and the valid tuple. -/
def closedComparisonState := ↥(Icc (0:ℝ) y₀) × ComparisonState

/-- Blueprint v5:claim:mass-weighted-terminal-expectation. Rank steps suffice
because every nonzero nonterminal transition lowers complexity by one. -/
theorem mass_weighted_terminal_expectation (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (x : ComparisonState) :
    massTerminalExpectation Y x.rank (fun q => ratio P q.genus q.degrees Y) x ≤
      ratio P x.genus x.degrees Y := by
  exact WP.V5.FoundationsWalkProof.mass_weighted_terminal_expectation_proved P Y hY x

/-- Blueprint v5:claim:positive-pivot-probability-kernel. The linear mass one
and subaveraging concern the original comparison ratio, not arbitrary data. -/
theorem positive_pivot_probability_kernel (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (x : ComparisonState) (hx : ¬ x.terminal)
    (hp : 0 < x.pivot) :
    linearMass Y x = 1 ∧ (∑ i, linearProbability Y x i) = 1 ∧
      (∀ i, 0 ≤ linearProbability Y x i) ∧
      (∑ i, linearProbability Y x i *
        ratio P (x.linearChild i).genus (x.linearChild i).degrees Y) ≤
          ratio P x.genus x.degrees Y := by
  exact WP.V5.FoundationsWalkProof.positive_pivot_probability_kernel_proved P Y hY x hx hp

/-- Blueprint v5:eq:H27. Birth and death probabilities are the sums of the
actual transitions increasing and decreasing the number of zero entries. -/
theorem zero_birth_death_comparison (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (x : ComparisonState) (hx : ¬ x.terminal) (hZ : 1 ≤ x.zeroCount)
    (hcase : 0 < x.pivot ∨ 2 ≤ x.zeroCount) :
    (∑ i, if x.zeroCount < (x.linearChild i).zeroCount then
      linearProbability Y x i else 0) ≤
      4*(∑ i, if (x.linearChild i).zeroCount < x.zeroCount then
        linearProbability Y x i else 0)/(x.zeroCount:ℝ) := by
  exact WP.V5.FoundationsBirthDeathProof.source_zero_birth_death_comparison Y hY x hx hZ hcase

/-- Blueprint v5:eq:H28. A single constant works for every initial state,
parameter and complete rank-bounded stopped path. -/
theorem logarithmic_zero_barrier :
    ∃ C : ℝ, 0 < C ∧ ∀ Y ∈ Icc (0:ℝ) y₀, ∀ x : ComparisonState,
      1/2 ≤ linearBarrierSurvival Y x.rank
        ((x.zeroCount:ℝ)+C+C*Real.log ((x.rank:ℝ)+1)) x := by
  exact WP.V5.FoundationsBarrierProof.logarithmic_zero_barrier_proved

/-- Blueprint v5:eq:H40. The maximum is the existing maximum over actual
valid tuples and the compact parameter interval. -/
theorem no_exponential_record_growth (P : PsiTheory) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
      Filter.limsup (fun h : ℕ => Real.log (clippedComplexityMaximum P c h)/(h:ℝ))
        atTop ≤ 0 := by
  exact WP.V5.FoundationsRecordProof.no_exponential_record_growth_proved P

end WP.V5.Task2.Foundations
