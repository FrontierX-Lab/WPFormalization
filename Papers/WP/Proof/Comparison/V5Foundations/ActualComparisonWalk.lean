import Papers.WP.Proof.Comparison.V5Foundations.ActualComparisonWalkDefinitions
import Papers.WP.Proof.Comparison.LowerProof
/-! Finite actual weighted terminal expectation and the original positive
pivot probability kernel. No abstract transition law is substituted. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsWalkProof
open Set
open WP.V5.Task2.Foundations

lemma mass_terminal_expectation_le_ratio (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (n : ℕ) (x : ComparisonState) :
    massTerminalExpectation Y n (fun q => ratio P q.genus q.degrees Y) x ≤
      ratio P x.genus x.degrees Y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    classical
    rw [massTerminalExpectation_succ]
    split_ifs with ht
    · rfl
    · calc _ ≤ ∑ i, x.linearWeight Y i *
                 ratio P (x.linearChild i).genus (x.linearChild i).degrees Y := by
                exact Finset.sum_le_sum (fun i _ =>
                  mul_le_mul_of_nonneg_left (ih (x.linearChild i)) (x.linearWeight_nonneg Y hY i))
           _ ≤ _ := x.linear_weight_subaverage P Y hY ht

theorem mass_weighted_terminal_expectation_proved (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (x : ComparisonState) :
    massTerminalExpectation Y x.rank (fun q => ratio P q.genus q.degrees Y) x ≤
      ratio P x.genus x.degrees Y :=
  mass_terminal_expectation_le_ratio P Y hY x.rank x

theorem positive_pivot_probability_kernel_proved (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (x : ComparisonState) (hx : ¬ x.terminal)
    (hp : 0 < x.pivot) :
    linearMass Y x = 1 ∧ (∑ i, linearProbability Y x i) = 1 ∧
      (∀ i, 0 ≤ linearProbability Y x i) ∧
      (∑ i, linearProbability Y x i *
        ratio P (x.linearChild i).genus (x.linearChild i).degrees Y) ≤
          ratio P x.genus x.degrees Y := by
  have hmass : linearMass Y x = 1 := by
    rw [linearMass,x.linear_weight_mass_eq Y hx]
    exact linearRawMass_positive_pivot Y hY x.genus x.pivot x.tail
      (x.nonterminal_genus hx) hp x.pivot_admissible
  have he (i : x.linearIndex) : linearProbability Y x i = x.linearWeight Y i := by
    rw [linearProbability,hmass,div_one]
  refine ⟨hmass,?_,?_,?_⟩
  · simpa only [he,linearMass] using hmass
  · intro i
    rw [he]
    exact x.linearWeight_nonneg Y hY i
  · simpa only [he] using x.linear_weight_subaverage P Y hY hx

end WP.V5.FoundationsWalkProof
