import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.CoefficientOrder
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

lemma formal_cauchy_hasSum (A B : PowerSeries ℝ) (x u v : ℝ) (hx : 0 ≤ x)
    (hA0 : ∀ n, 0 ≤ PowerSeries.coeff n A) (hB0 : ∀ n, 0 ≤ PowerSeries.coeff n B)
    (hA : HasSum (fun n => PowerSeries.coeff n A * x^n) u)
    (hB : HasSum (fun n => PowerSeries.coeff n B * x^n) v) :
    HasSum (fun n => PowerSeries.coeff n (A*B) * x^n) (u*v) := by
  have hAnorm : Summable (fun n => ‖PowerSeries.coeff n A * x^n‖) :=
    hA.summable.congr (fun n => by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hA0 n) (pow_nonneg hx n))])
  have hBnorm : Summable (fun n => ‖PowerSeries.coeff n B * x^n‖) :=
    hB.summable.congr (fun n => by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hB0 n) (pow_nonneg hx n))])
  have hsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hAnorm hBnorm).of_norm
  have heq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hAnorm hBnorm
  rw [hA.tsum_eq,hB.tsum_eq] at heq
  rw [heq]
  convert hsum.hasSum using 1
  funext n
  rw [PowerSeries.coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hdegree := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [←hdegree,pow_add]
  ring

lemma formal_product_hasSum {ι : Type*} (s : Finset ι) (A : ι → PowerSeries ℝ) (y : ι → ℝ)
    (x : ℝ) (hx : 0 ≤ x)
    (hA0 : ∀ i ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (A i))
    (hA : ∀ i ∈ s, HasSum (fun n => PowerSeries.coeff n (A i) * x^n) (y i)) :
    HasSum (fun n => PowerSeries.coeff n (∏ i ∈ s, A i) * x^n) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext n
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one,hn]
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      formal_cauchy_hasSum (A i) (∏ k ∈ s, A k) x (y i) (∏ k ∈ s, y k) hx
        (hA0 i (Finset.mem_insert_self _ _))
        (coeff_prod_nonnegative s A (fun k hk => hA0 k (Finset.mem_insert_of_mem hk)))
        (hA i (Finset.mem_insert_self _ _))
        (ih (fun k hk => hA0 k (Finset.mem_insert_of_mem hk))
          (fun k hk => hA k (Finset.mem_insert_of_mem hk)))

end WP.V5.Stage1.BoundaryGraph
