import Papers.WP.Proof.Marked.CuspPolynomialRatio
import Papers.WP.Proof.Marked.CuspPolynomialGenusBoundary

/-! Actual finite label sums and summable kernel contributions preserve
the coefficientwise degree budget in the anonymous cusp count. -/

noncomputable section
namespace WP.HigherOrder
open Finset PowerSeries

theorem series_cusp_polynomial_add (F G : ℕ → Series) (K : ℕ)
    (hF : SeriesCuspPolynomialThrough F K) (hG : SeriesCuspPolynomialThrough G K) :
    SeriesCuspPolynomialThrough (fun n => F n+G n) K := by
  intro i hi
  obtain ⟨f,hf,he⟩ := hF i hi
  obtain ⟨g,hg,hv⟩ := hG i hi
  exact ⟨f+g,Polynomial.natDegree_add_le_of_degree_le hf hg,by
    intro n
    simp only [Polynomial.eval_add,he,hv,map_add]⟩

theorem series_cusp_polynomial_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → Series) (K : ℕ)
    (hF : ∀ j ∈ s, SeriesCuspPolynomialThrough (F j) K) :
    SeriesCuspPolynomialThrough (fun n => ∑ j ∈ s,F j n) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using series_cusp_polynomial_constant 0 K
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact series_cusp_polynomial_add (F j) _ K (hF j (mem_insert_self _ _))
      (ih fun i hi => hF i (mem_insert_of_mem hi))

theorem series_cusp_polynomial_coefficientSum (F : ℕ → ℕ → Series) (K : ℕ)
    (hF : ∀ l, SeriesCuspPolynomialThrough (fun n => F n l) K)
    (hSumm : ∀ n i : ℕ, i ≤ K → Summable fun l => PowerSeries.coeff i (F n l)) :
    SeriesCuspPolynomialThrough (fun n => coefficientSum (F n)) K := by
  intro i hi
  obtain ⟨q,hq,he⟩ := tsum_cusp_polynomial_of_nodes i
    (fun n l => PowerSeries.coeff i (F n l)) (fun l => hF l i hi)
    (fun n _ => hSumm n i hi)
  exact ⟨q,hq,by intro n; rw [coefficientSum_coeff]; exact he n⟩

theorem polynomial_cusp_finset_sum {ι : Type*} (S : Finset ι) (K : ℕ)
    (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ S, ∃ p : Polynomial ℝ, p.natDegree ≤ K ∧ ∀ n : ℕ, p.eval (n:ℝ)=f i n) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ K ∧ ∀ n : ℕ, p.eval (n:ℝ)=∑ i ∈ S,f i n := by
  classical
  choose p hp he using h
  let q (i : ι) : Polynomial ℝ := if hi : i ∈ S then p i hi else 0
  refine ⟨∑ i ∈ S,q i,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    simpa only [q,dite_eq_left hi] using hp i hi
  · intro n
    rw [Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro i hi
    simpa only [q,dite_eq_left hi] using he i hi n

end WP.HigherOrder
