import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! The offspring second-order remainder as a bounded sum of powers.
The formula stays valid on the closed unit interval, including zero. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The exact second-order divided difference of one monomial, extended at one. -/
def offspringQuadraticTerm (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, s ^ i

private theorem pow_sub_one_eq_geom_sum (s : ℝ) (k : ℕ) :
    s ^ k - 1 = (s - 1) * (∑ i ∈ Finset.range k, s ^ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
    ring

/-- Exact quadratic expansion for one offspring monomial. -/
theorem pow_eq_affine_add_offspringQuadraticTerm (s : ℝ) (k : ℕ) :
    s ^ k = 1 + (k : ℝ) * (s - 1) + (s - 1)^2 * offspringQuadraticTerm k s := by
  induction k with
  | zero => simp [offspringQuadraticTerm]
  | succ k ih =>
    rw [offspringQuadraticTerm, Finset.sum_range_succ, ← offspringQuadraticTerm,
      Nat.cast_succ, mul_add]
    have hGeom := pow_sub_one_eq_geom_sum s k
    calc
      s ^ (k + 1) = s ^ k + (s - 1) * s ^ k := by rw [pow_succ]; ring
      _ = _ := by linear_combination ih + (s - 1) * hGeom

private theorem offspringQuadraticTerm_one (k : ℕ) :
    offspringQuadraticTerm k 1 = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp [offspringQuadraticTerm]
  | succ k ih =>
    rw [offspringQuadraticTerm, Finset.sum_range_succ, ← offspringQuadraticTerm, ih,
      Nat.cast_succ]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

private theorem offspringQuadraticTerm_continuous (k : ℕ) :
    Continuous (offspringQuadraticTerm k) := by
  unfold offspringQuadraticTerm
  fun_prop

theorem offspringQuadraticTerm_bounds (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 ≤ offspringQuadraticTerm k s ∧ offspringQuadraticTerm k s ≤ (k : ℝ)^2 := by
  unfold offspringQuadraticTerm
  refine ⟨Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hs.1 _), ?_⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range k, (k : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ _ ∈ Finset.range j, (1 : ℝ) := by
          exact Finset.sum_le_sum fun _ _ => pow_le_one₀ hs.1 hs.2
        _ ≤ (k : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact_mod_cast (Finset.mem_range.mp hj).le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two]

/-- The averaged quadratic remainder converges from below at one for every
nonnegative weight with summable second moment. -/
theorem weighted_offspringQuadraticTerm_tendsto (p : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hSecond : Summable (fun k : ℕ => p k * (k : ℝ)^2)) :
    Tendsto (fun s : ℝ => ∑' k : ℕ, p k * offspringQuadraticTerm k s) (𝓝[<] (1 : ℝ))
      (𝓝 (∑' k : ℕ, p k * ((k : ℝ) * ((k : ℝ) - 1) / 2))) := by
  simp_rw [← offspringQuadraticTerm_one]
  apply tendsto_tsum_of_dominated_convergence hSecond
  · intro k
    exact ((offspringQuadraticTerm_continuous k).const_mul (p k)).continuousAt
      |>.continuousWithinAt
  · filter_upwards [eventually_gt_nhds (by norm_num : 0 < (1 : ℝ)) |>.filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hPos hLt
    intro k
    have h := offspringQuadraticTerm_bounds k ⟨hPos.le, le_of_lt hLt⟩
    rw [Real.norm_of_nonneg (mul_nonneg (hp k) h.1)]
    exact mul_le_mul_of_nonneg_left h.2 (hp k)

end WP.V5.Brownian.BC.OrdinaryOffspring
