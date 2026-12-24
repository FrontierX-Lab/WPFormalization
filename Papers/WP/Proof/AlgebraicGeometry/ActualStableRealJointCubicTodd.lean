import Mathlib.NumberTheory.Bernoulli

/-! Degree ten in the smooth Todd factor and in the normal crossing correction.
We expand T(x)T(y)/T(x+y), where T(z) = z/(1-exp(-z)).
The correction on a node has bidegrees (a+1,b+1) before division by xy. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

namespace Todd

def line (k : ℕ) : ℚ := bernoulli' k / k.factorial

theorem line_eq (k : ℕ) : line k = PowerSeries.coeff k (bernoulli'PowerSeries ℚ) := by
  simp [line,bernoulli'PowerSeries]

/-- Coefficient of x^i y^j in (1-exp(-(x+y)))/(x+y). -/
def reciprocal (i j : ℕ) : ℚ :=
  (-1) ^ (i+j) * (i+j).choose i / (i+j+1).factorial

def node (a b : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (a+2), ∑ j ∈ Finset.range (b+2),
    line i * line j * reciprocal (a+1-i) (b+1-j)

private def table : List ℚ :=
  [1,1/2,1/12,0,-1/720,0,1/30240,0,-1/1209600,0,1/47900160]

private theorem correct (k : ℕ) (hk : k ≤ 10) : line k = table[k]! := by
  have h6 : bernoulli' 6 = 1 / 42 := by
    have he := sum_bernoulli' 7
    norm_num [Finset.sum_range_succ,Nat.choose,bernoulli'_eq_zero_of_odd
      (show Odd 5 by decide) (by decide)] at he
    linarith
  have h8 : bernoulli' 8 = -1 / 30 := by
    have he := sum_bernoulli' 9
    norm_num [Finset.sum_range_succ,Nat.choose,h6,bernoulli'_eq_zero_of_odd
      (show Odd 5 by decide) (by decide),bernoulli'_eq_zero_of_odd
      (show Odd 7 by decide) (by decide)] at he
    linarith
  have h10 : bernoulli' 10 = 5 / 66 := by
    have he := sum_bernoulli' 11
    norm_num [Finset.sum_range_succ,Nat.choose,h6,h8,bernoulli'_eq_zero_of_odd
      (show Odd 5 by decide) (by decide),bernoulli'_eq_zero_of_odd
      (show Odd 7 by decide) (by decide),bernoulli'_eq_zero_of_odd
      (show Odd 9 by decide) (by decide)] at he
    linarith
  interval_cases k <;>
    norm_num [line,Nat.factorial,table,h6,h8,h10,bernoulli'_eq_zero_of_odd
      (show Odd 5 by decide) (by decide),bernoulli'_eq_zero_of_odd
      (show Odd 7 by decide) (by decide),bernoulli'_eq_zero_of_odd
      (show Odd 9 by decide) (by decide)]

theorem line_ten : line 10 = 1 / 47900160 := by
  rw [correct 10 le_rfl]
  rfl

private def value (a b : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (a+2), ∑ j ∈ Finset.range (b+2),
    table[i]! * table[j]! * reciprocal (a+1-i) (b+1-j)

private theorem small (a b : ℕ) (h : a + b = 8) : node a b = value a b := by
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  rw [correct i (by omega),correct j (by omega)]

private theorem rows : ∀ a : Fin 9,
    value a.val (8-a.val) = (-1 : ℚ)^a.val / 47900160 := by
  intro a
  fin_cases a <;> norm_num [value,Finset.sum_range_succ,reciprocal,table,Nat.choose,Nat.factorial]

theorem node_eight (i : ℕ) (hi : i ≤ 8) :
    node i (8-i) = (-1 : ℚ)^i * line 10 := by
  rw [small _ _ (by omega),line_ten,mul_one_div]
  exact rows ⟨i,by omega⟩

end Todd

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
