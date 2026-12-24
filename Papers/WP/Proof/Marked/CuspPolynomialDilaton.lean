import Papers.WP.Proof.Marked.CuspPolynomialSeries
import Papers.WP.Proof.HigherOrder.CuspRemainderIdentity

/-! The original dilaton sum preserves the degree in the cusp count. -/

noncomputable section
namespace WP.HigherOrder
open Set PowerSeries

theorem formal_cusp_polynomial_of_shifted_heads (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (K : ℕ)
    (hProfile : ∀ l : ℕ, SeriesCuspPolynomialThrough
      (fun n => formalProfile P Y ((l+1)::List.replicate n 0)) K) :
    SeriesCuspPolynomialThrough (formalCusp P Y) K := by
  intro i hi
  let f (n l : ℕ) : ℝ := (A Y)⁻¹*(bCoeff Y (l+1)*
    PowerSeries.coeff i (complexityShift (-1) (formalProfile P Y ((l+1)::List.replicate n 0))))
  have hLocal (l : ℕ) :
      ∃ q : Polynomial ℝ, q.natDegree ≤ i ∧ ∀ n : ℕ, q.eval (n:ℝ) = f n l := by
    have ht := series_cusp_polynomial_affine_shift
      (fun n => formalProfile P Y ((l+1)::List.replicate n 0)) K (-1) 0 (hProfile l)
    obtain ⟨q,hq,he⟩ := ht i hi
    refine ⟨Polynomial.C ((A Y)⁻¹*bCoeff Y (l+1))*q,?_,?_⟩
    · exact Polynomial.natDegree_mul_le.trans (by
        simpa only [Polynomial.natDegree_C,zero_add] using hq)
    · intro n
      rw [Polynomial.eval_mul,Polynomial.eval_C,he]
      simp only [f,zero_mul,add_zero,mul_assoc]
  have hsum (n : ℕ) : Summable (f n) := (shifted_head_coeff_summable P n i Y hY).mul_left _
  obtain ⟨q,hq,hqv⟩ := tsum_cusp_polynomial_of_nodes i f hLocal (fun n _ => hsum n)
  refine ⟨q,hq,?_⟩
  intro n
  rw [hqv,formalCusp_recursion P Y hY n]
  simp only [cuspSeries,PowerSeries.coeff_C_mul,coefficientSum_coeff,f,tsum_mul_left]

end WP.HigherOrder
