import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Polynomial dependence of finite losses selecting anonymous cusp labels. -/

noncomputable section
namespace WP.HigherOrder
open Polynomial Finset

/-- A polynomial with exactly the natural binomial coefficient at every
nonnegative integer, including the zero values below its index. -/
def cuspChoosePolynomial (s : ℕ) : Polynomial ℝ :=
  C ((s.factorial:ℝ)⁻¹) * descPochhammer ℝ s

theorem cuspChoosePolynomial_degree_le (s : ℕ) :
    (cuspChoosePolynomial s).natDegree ≤ s := by
  unfold cuspChoosePolynomial
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add,descPochhammer_natDegree])

@[simp]
theorem cuspChoosePolynomial_eval_nat (s n : ℕ) :
    (cuspChoosePolynomial s).eval (n:ℝ) = (n.choose s:ℝ) := by
  unfold cuspChoosePolynomial
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,
    inv_mul_cancel₀ (by positivity),one_mul]

/-- At a fixed loss, count subsets of anonymous cusp labels by cardinality.
The binomial polynomial pays exactly the cardinality in the degree budget. -/
theorem finite_cusp_loss_polynomial (K : ℕ) (f : ℕ → ℕ → ℝ)
    (hLocal : ∀ s ≤ K, ∃ q : Polynomial ℝ,
      q.natDegree ≤ K-s ∧ ∀ n ≥ s, q.eval (n:ℝ) = f s n) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ K ∧ ∀ n : ℕ,
      q.eval (n:ℝ) = ∑ s ∈ range (K+1), (n.choose s:ℝ)*f s n := by
  classical
  choose localPoly hdegree hvalue using hLocal
  let q (s : ℕ) : Polynomial ℝ :=
    if hs : s ≤ K then cuspChoosePolynomial s * localPoly s hs else 0
  refine ⟨∑ s ∈ range (K+1), q s, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro s hs
    have hs' : s ≤ K := Nat.le_of_lt_succ (mem_range.mp hs)
    simp only [q,dif_pos hs']
    exact natDegree_mul_le.trans ((add_le_add (cuspChoosePolynomial_degree_le s) (hdegree s hs')).trans
      (le_of_eq (Nat.add_sub_of_le hs')))
  · intro n
    rw [eval_finsetSum]
    apply sum_congr rfl
    intro s hs
    have hs' : s ≤ K := Nat.le_of_lt_succ (mem_range.mp hs)
    simp only [q,dif_pos hs',eval_mul,cuspChoosePolynomial_eval_nat]
    by_cases hn : s ≤ n
    · rw [hvalue s hs' n hn]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hn),Nat.cast_zero,zero_mul,zero_mul]

/-- Summation of local coefficients preserves the cusp degree once the
actual interpolation node series are summable. -/
theorem tsum_cusp_polynomial_of_nodes {α : Type*} (K : ℕ) (f : ℕ → α → ℝ)
    (hLocal : ∀ x, ∃ q : Polynomial ℝ, q.natDegree ≤ K ∧ ∀ n : ℕ, q.eval (n:ℝ) = f n x)
    (hSummable : ∀ j ≤ K, Summable (f j)) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ K ∧ ∀ n : ℕ,
      q.eval (n:ℝ) = ∑' x, f n x := by
  let s := range (K+1)
  let v : ℕ → ℝ := fun j => (j:ℝ)
  have hInj : Set.InjOn v (s : Set ℕ) := fun _ _ _ _ h => Nat.cast_injective h
  have hCard : s.card = K+1 := card_range _
  refine ⟨Lagrange.interpolate s v (fun j => ∑' x, f j x), ?_, ?_⟩
  · rw [Lagrange.interpolate_apply]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,Lagrange.natDegree_basis hInj hj,hCard]
    omega
  · intro n
    rw [Lagrange.interpolate_apply,eval_finsetSum]
    simp only [eval_mul,eval_C]
    have hEq (x : α) : f n x = ∑ j ∈ s, (Lagrange.basis s v j).eval (n:ℝ)*f j x := by
      obtain ⟨q,hq,he⟩ := hLocal x
      have hdeg : q.degree < (s.card : WithBot ℕ) := by
        rw [hCard]
        have hh : q.natDegree < K+1 := by omega
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hh)
      have hInterp := congrArg (Polynomial.eval (n:ℝ)) (Lagrange.eq_interpolate hInj hdeg)
      simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] at hInterp
      rw [← he n,hInterp]
      apply sum_congr rfl
      intro j _
      rw [he j,mul_comm]
    have hs (j : ℕ) (hj : j ∈ s) :
        Summable fun x => (Lagrange.basis s v j).eval (n:ℝ)*f j x :=
      (hSummable j (Nat.le_of_lt_succ (mem_range.mp hj))).mul_left _
    rw [tsum_congr hEq,Summable.tsum_finsetSum hs]
    apply sum_congr rfl
    intro j _
    rw [tsum_mul_left,mul_comm]

end WP.HigherOrder
