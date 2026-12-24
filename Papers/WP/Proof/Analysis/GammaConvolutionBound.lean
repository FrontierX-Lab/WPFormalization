import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Algebra.BigOperators.Intervals

/-! Gamma product bounds for the interior terms of the normalized convolution. -/
noncomputable section
namespace WP.Analysis
open Set
open scoped BigOperators

/-- With the sum of its positive arguments fixed, a Gamma product is bounded
by the product at the endpoints of the permitted interval. -/
theorem Gamma_mul_reflection_le_endpoints (a b x : ℝ)
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.Gamma x * Real.Gamma (a + b - x) ≤ Real.Gamma a * Real.Gamma b := by
  have hab : a ≤ b := hax.trans hxb
  rcases hab.eq_or_lt with hab | hab
  · have hxa : x = a := le_antisymm (hxb.trans hab.symm.le) hax
    subst b
    simp [hxa]
  have hb : 0 < b := ha.trans hab
  have hx : 0 < x := ha.trans_le hax
  have hy : 0 < a + b - x := by linarith
  let u := (b - x) / (b - a)
  let v := (x - a) / (b - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxb) (sub_pos.mpr hab).le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab).le
  have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
  have hux : u * a + v * b = x := by
    dsimp [u, v]
    field_simp
    ring
  have hvx : v * a + u * b = a + b - x := by
    dsimp [u, v]
    field_simp
    ring
  have h1 := Real.convexOn_log_Gamma.2 ha hb hu hv huv
  have h2 := Real.convexOn_log_Gamma.2 ha hb hv hu (by linarith : v + u = 1)
  simp only [Function.comp_apply, smul_eq_mul, hux, hvx] at h1 h2
  apply (Real.log_le_log_iff (mul_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos hy))
    (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))).mp
  rw [Real.log_mul (Real.Gamma_pos_of_pos hx).ne' (Real.Gamma_pos_of_pos hy).ne',
    Real.log_mul (Real.Gamma_pos_of_pos ha).ne' (Real.Gamma_pos_of_pos hb).ne']
  have hla := congrArg (fun t : ℝ => t * Real.log (Real.Gamma a)) huv
  have hlb := congrArg (fun t : ℝ => t * Real.log (Real.Gamma b)) huv
  simp only [add_mul, one_mul] at hla hlb
  linarith

/-- Four Gamma recurrences give a fourth-power denominator uniformly above
any positive lower bound for the first recurrence factor. -/
theorem Gamma_div_Gamma_add_four_le (x t : ℝ) (ht : 0 < t) (htx : t ≤ x) :
    Real.Gamma x / Real.Gamma (x + 4) ≤ 1 / t ^ 4 := by
  have hx : 0 < x := ht.trans_le htx
  have h1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have h2 : Real.Gamma (x + 2) = (x + 1) * Real.Gamma (x + 1) := by
    convert Real.Gamma_add_one (s := x + 1) (by linarith) using 1
    congr 1
    ring
  have h3 : Real.Gamma (x + 3) = (x + 2) * Real.Gamma (x + 2) := by
    convert Real.Gamma_add_one (s := x + 2) (by linarith) using 1
    congr 1
    ring
  have h4 : Real.Gamma (x + 4) = (x + 3) * Real.Gamma (x + 3) := by
    convert Real.Gamma_add_one (s := x + 3) (by linarith) using 1
    congr 1
    ring
  have hg : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hg4 : 0 < Real.Gamma (x + 4) := Real.Gamma_pos_of_pos (by linarith)
  have hp : t ^ 4 ≤ (x + 3) * (x + 2) * (x + 1) * x := by
    calc
      t ^ 4 = t * t * t * t := by ring
      _ ≤ (x + 3) * (x + 2) * (x + 1) * x := by gcongr <;> linarith
  apply (div_le_div_iff₀ hg4 (pow_pos ht 4)).mpr
  rw [h4, h3, h2, h1]
  nlinarith [mul_le_mul_of_nonneg_right hp hg.le]

/-- Every interior summand is bounded by the endpoint Gamma product divided
by four recurrence factors, each at least `n`. -/
theorem gammaConvolution_interior_term_le (n j : ℕ) (hn : 4 ≤ n)
    (hj : j ∈ Finset.Icc 2 (n - 1)) :
    Real.Gamma (2 * (j : ℝ) - 1 / 2) *
      Real.Gamma (2 * ((n + 1 - j : ℕ) : ℝ) - 1 / 2) /
      Real.Gamma (2 * (n : ℝ) + 3 / 2) ≤ Real.Gamma (7 / 2) / (n : ℝ) ^ 4 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hjlo : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hjnat : j + 1 ≤ n := by have := (Finset.mem_Icc.mp hj).2; omega
  have hjhi : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjnat
  have hcast : ((n + 1 - j : ℕ) : ℝ) = (n : ℝ) + 1 - j := by
    rw [Nat.cast_sub (by omega : j ≤ n + 1), Nat.cast_add, Nat.cast_one]
  have hprod := Gamma_mul_reflection_le_endpoints (7 / 2) (2 * (n : ℝ) - 5 / 2)
    (2 * (j : ℝ) - 1 / 2) (by norm_num) (by linarith) (by linarith)
  have he : 7 / 2 + (2 * (n : ℝ) - 5 / 2) - (2 * (j : ℝ) - 1 / 2) =
      2 * ((n + 1 - j : ℕ) : ℝ) - 1 / 2 := by rw [hcast]; ring
  rw [he] at hprod
  have hg : 0 < Real.Gamma (2 * (n : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hratio := Gamma_div_Gamma_add_four_le (2 * (n : ℝ) - 5 / 2) (n : ℝ)
    (by linarith) (by linarith)
  have hden : 2 * (n : ℝ) - 5 / 2 + 4 = 2 * (n : ℝ) + 3 / 2 := by ring
  rw [hden] at hratio
  calc
    _ ≤ (Real.Gamma (7 / 2) * Real.Gamma (2 * (n : ℝ) - 5 / 2)) /
        Real.Gamma (2 * (n : ℝ) + 3 / 2) := div_le_div_of_nonneg_right hprod hg.le
    _ = Real.Gamma (7 / 2) * (Real.Gamma (2 * (n : ℝ) - 5 / 2) /
        Real.Gamma (2 * (n : ℝ) + 3 / 2)) := by ring
    _ ≤ Real.Gamma (7 / 2) * (1 / (n : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hratio (Real.Gamma_pos_of_pos (by norm_num)).le
    _ = _ := by ring

/-- The full interior Gamma convolution is `O(n⁻³)` with the explicit fixed
constant `Γ(7/2)`. Both endpoint terms are excluded. -/
theorem gammaConvolution_interior_sum_le (n : ℕ) (hn : 4 ≤ n) :
    (∑ j ∈ Finset.Icc 2 (n - 1), Real.Gamma (2 * (j : ℝ) - 1 / 2) *
      Real.Gamma (2 * ((n + 1 - j : ℕ) : ℝ) - 1 / 2)) /
      Real.Gamma (2 * (n : ℝ) + 3 / 2) ≤ Real.Gamma (7 / 2) / (n : ℝ) ^ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcard : ((Finset.Icc 2 (n - 1)).card : ℝ) ≤ n := by
    exact_mod_cast (show (Finset.Icc 2 (n - 1)).card ≤ n by rw [Nat.card_Icc]; omega)
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 2 (n - 1), Real.Gamma (7 / 2) / (n : ℝ) ^ 4 :=
      Finset.sum_le_sum (fun j hj => gammaConvolution_interior_term_le n j hn hj)
    _ = ((Finset.Icc 2 (n - 1)).card : ℝ) * (Real.Gamma (7 / 2) / (n : ℝ) ^ 4) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (Real.Gamma (7 / 2) / (n : ℝ) ^ 4) := by
      apply mul_le_mul_of_nonneg_right hcard
      exact div_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le (pow_nonneg hn0.le 4)
    _ = _ := by field_simp

end WP.Analysis
