import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! The rational bound for the original leading signed measure's Cauchy series. -/

set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open scoped BigOperators

private theorem inverseSquareHalf_partial (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 3/2)^2) ≤ 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      let x := (N : ℝ) + 1
      have hx : 0 < x := by dsimp [x]; positivity
      have hTerm : 1 / (x+1/2)^2 ≤ 1/x - 1/(x+1) := by
        calc
          _ ≤ 1/(x*(x+1)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          _ = _ := by field_simp [hx.ne', show x+1 ≠ 0 by positivity]; ring
      rw [Finset.sum_range_succ]
      push_cast
      change (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 3/2)^2) +
        1 / ((N : ℝ) + 3/2)^2 ≤ 1 - 1 / ((N : ℝ) + 1 + 1)
      have hE : (N : ℝ) + 3/2 = x + 1/2 := by dsimp [x]; ring
      rw [hE]
      change _ ≤ 1 - 1 / (x+1)
      linarith only [ih,hTerm]

private theorem inverseCubeTail_partial (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 11)^3) ≤
      1 / (200 : ℝ) - 1 / (2 * ((N : ℝ) + 10)^2) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      let x := (N : ℝ) + 10
      have hx : 0 < x := by dsimp [x]; positivity
      have hy : 0 < x + 1 := by positivity
      have hTerm : 1/(x+1)^3 ≤ 1/(2*x^2) - 1/(2*(x+1)^2) := by
        field_simp [hx.ne',hy.ne']
        nlinarith only [hx,hy, mul_nonneg hx.le hy.le]
      rw [Finset.sum_range_succ]
      push_cast
      have hE : (N : ℝ) + 11 = x + 1 := by dsimp [x]; ring
      have hF : (N : ℝ) + 1 + 10 = x + 1 := by dsimp [x]; ring
      rw [hE,hF]
      linarith only [ih,hTerm]

private theorem inverseCube_partial (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 3)^3) ≤ (39 : ℝ)/500 := by
  have hStart : (∑ j ∈ Finset.range 8, 1 / ((j : ℝ) + 3)^3) + 1/(200 : ℝ) ≤ 39/500 := by
    norm_num [Finset.sum_range_succ]
  by_cases hN : N ≤ 8
  · have hle : (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 3)^3) ≤
        (∑ j ∈ Finset.range 8, 1 / ((j : ℝ) + 3)^3) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun _ _ _ => by positivity)
    linarith only [hle,hStart]
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 8 ≤ N by omega)
    rw [hi,Finset.sum_range_add]
    have hTerm (j : ℕ) : 1 / (((8+j : ℕ) : ℝ) + 3)^3 = 1 / ((j : ℝ) + 11)^3 := by
      push_cast
      congr 1
      ring
    simp only [hTerm]
    have ht := inverseCubeTail_partial i
    have hn : 0 ≤ 1 / (2 * ((i : ℝ) + 10)^2) := by positivity
    linarith only [ht,hn,hStart]

/-- The positive double-series weights in Huang Proposition 5.1 (5.9)
have the required absolute bound, including the endpoint contribution. -/
theorem leading_cauchy_variation_budget :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 3)^3) ∧
    Summable (fun j : ℕ => 1 / ((j : ℝ) + 3/2)^2) ∧
    2 + 27/4 * (∑' k : ℕ, 1 / ((k : ℝ) + 3)^3) *
        (4 + ∑' j : ℕ, 1 / ((j : ℝ) + 3/2)^2) +
      27/128 * (∑' j : ℕ, 1 / ((j : ℝ) + 3/2)^2) < 5 := by
  have hCube (k : ℕ) : 0 ≤ 1 / ((k : ℝ) + 3)^3 := by positivity
  have hSquare (j : ℕ) : 0 ≤ 1 / ((j : ℝ) + 3/2)^2 := by positivity
  have hSquarePartial (N : ℕ) : (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 3/2)^2) ≤ 1 :=
    (inverseSquareHalf_partial N).trans (sub_le_self _ (by positivity))
  have hS₁ := summable_of_sum_range_le hCube inverseCube_partial
  have hS₂ := summable_of_sum_range_le hSquare hSquarePartial
  have hC := Real.tsum_le_of_sum_range_le hCube inverseCube_partial
  have hS := Real.tsum_le_of_sum_range_le hSquare hSquarePartial
  have hS₀ : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 3/2)^2 := tsum_nonneg hSquare
  refine ⟨hS₁,hS₂,?_⟩
  calc
    _ ≤ 2 + (27/4 : ℝ) * (39/500) * (4+1) + (27/128)*1 := by
      gcongr
    _ < _ := by norm_num

end WP.V5.Spectral.LeadingMeasure
