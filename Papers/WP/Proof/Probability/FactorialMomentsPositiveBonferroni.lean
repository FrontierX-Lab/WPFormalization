import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Finite factorial-polynomial bounds for a point mass. These are the
Bonferroni bounds used to invert factorial moments, without an assumption
that the original probability generating functions are analytic. -/

noncomputable section
namespace WP.Probability
open Finset Filter
open scoped Topology

/-- The alternating factorial-moment polynomial for the atom at `k`. -/
def factorialAtomPolynomial (k m n : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j *
    (n.descFactorial (k + j) : ℝ) / ((k.factorial : ℝ) * (j.factorial : ℝ))

lemma choose_mul_choose_sub_eq_descFactorial (n k j : ℕ) :
    (n.choose k : ℝ) * ((n - k).choose j : ℝ) =
      (n.descFactorial (k + j) : ℝ) / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
  apply (eq_div_iff (by positivity)).mpr
  norm_cast
  calc
    n.choose k * (n - k).choose j * (k.factorial * j.factorial) =
        (n - k).descFactorial j * n.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ = n.descFactorial (k + j) := by
      simpa using Nat.descFactorial_mul_descFactorial (n := n) (k := k)
        (m := k + j) (Nat.le_add_right k j)

lemma factorialAtomPolynomial_eq_choose_sum (k m n : ℕ) :
    factorialAtomPolynomial k m n =
      (n.choose k : ℝ) * ∑ j ∈ range (m + 1),
        (-1 : ℝ) ^ j * ((n - k).choose j : ℝ) := by
  unfold factorialAtomPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, choose_mul_choose_sub_eq_descFactorial]
  ring

lemma factorialAtomPolynomial_remainder (k m n : ℕ) :
    factorialAtomPolynomial k m n =
      if n = k then 1 else
        (-1 : ℝ) ^ m * (n.choose k : ℝ) * ((n - k - 1).choose m : ℝ) := by
  rw [factorialAtomPolynomial_eq_choose_sum]
  by_cases hnk : n = k
  · subst n
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, one_mul, ite_true]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
      simp
    · simp
  · rw [ite_eq_right hnk]
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hgt)
      have hs : (∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((l + 1).choose j : ℝ)) =
          (-1 : ℝ) ^ m * (l.choose m : ℝ) := by
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := l) (m := m))
      rw [hl, hs]
      simp only [Nat.succ_sub_one]
      ring

/-- Odd truncations bound the point indicator from below, and even
truncations bound it from above. This holds for every nonnegative integer. -/
theorem factorialAtomPolynomial_bonferroni (k m n : ℕ) :
    factorialAtomPolynomial k (2 * m + 1) n ≤ (if n = k then 1 else 0 : ℝ) ∧
      (if n = k then 1 else 0 : ℝ) ≤ factorialAtomPolynomial k (2 * m) n := by
  rw [factorialAtomPolynomial_remainder, factorialAtomPolynomial_remainder]
  by_cases h : n = k
  · simp [h]
  · simp only [h, ite_false, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul,
      neg_one_mul]
    constructor
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · positivity

/-- Substituting Poisson factorial moments into the atom polynomial gives
partial exponential sums converging to the Poisson point mass. -/
lemma tendsto_factorialAtomPolynomial_poisson (k : ℕ) (r : ℝ) :
    Tendsto (fun m => ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * r ^ (k + j) /
      ((k.factorial : ℝ) * (j.factorial : ℝ))) atTop
      (𝓝 (Real.exp (-r) * r ^ k / (k.factorial : ℝ))) := by
  have h := ((NormedSpace.expSeries_div_hasSum_exp (-r)).mul_left
    (r ^ k / (k.factorial : ℝ))).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  · funext m
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add, neg_eq_neg_one_mul, mul_pow]
    ring
  · congr 1
    ring

/-- A two-stage squeeze: each fixed lower/upper approximation has a limit,
and the limits of the approximations approach the same value. -/
lemma tendsto_of_bonferroni_limits {a : ℕ → ℝ} {lower upper : ℕ → ℕ → ℝ}
    {lowerLimit upperLimit : ℕ → ℝ} {L : ℝ}
    (hbound : ∀ m, ∀ᶠ n in atTop, lower m n ≤ a n ∧ a n ≤ upper m n)
    (hlower : ∀ m, Tendsto (lower m) atTop (𝓝 (lowerLimit m)))
    (hupper : ∀ m, Tendsto (upper m) atTop (𝓝 (upperLimit m)))
    (hlowerLimit : Tendsto lowerLimit atTop (𝓝 L))
    (hupperLimit : Tendsto upperLimit atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨m, hm⟩ := (hlowerLimit.eventually (eventually_gt_nhds hb)).exists
    filter_upwards [(hlower m).eventually (eventually_gt_nhds hm), hbound m] with n hn hbn
    exact hn.trans_le hbn.1
  · intro b hb
    obtain ⟨m, hm⟩ := (hupperLimit.eventually (eventually_lt_nhds hb)).exists
    filter_upwards [(hupper m).eventually (eventually_lt_nhds hm), hbound m] with n hn hbn
    exact hbn.2.trans_lt hn

end WP.Probability
