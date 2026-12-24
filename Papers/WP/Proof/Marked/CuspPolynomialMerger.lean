import Papers.WP.Proof.Marked.CuspPolynomialSums
import Papers.WP.Proof.Marked.CuspMergerLabels
import Papers.WP.Proof.HigherOrder.RecursiveMerger

/-! The fixed labels in the original merger row spend one power of the
reciprocal variable. The anonymous zero labels spend the same power in their
actual multiplicity. -/

noncomputable section
namespace WP.HigherOrder
open Set Finset PowerSeries

set_option maxHeartbeats 800000 in
theorem mergerSeries_cusp_polynomial (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (t K : ℕ) (d : List ℕ)
    (hProfile : ∀ w : List ℕ, SeriesCuspPolynomialThrough
      (fun n => formalProfile P Y (w++List.replicate n 0)) K)
    (hCusp : SeriesCuspPolynomialThrough (formalCusp P Y) K) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ K+1 ∧ ∀ n : ℕ,
      q.eval (n:ℝ) = PowerSeries.coeff (K+1)
        (mergerSeries Y (formalHierarchyJet P Y) t (d++List.replicate n 0)) := by
  let kernelPoint (a : ℕ) (w : List ℕ) (n l : ℕ) : Series :=
    if 1 ≤ t+a+l then C (weight Y l) *
      complexityShift 1 (formalProfile P Y (((t+a+l-1)::w)++List.replicate n 0))
    else 0
  let kernel (a : ℕ) (w : List ℕ) (n : ℕ) : Series := coefficientSum (kernelPoint a w n)
  have hPoint (a : ℕ) (w : List ℕ) (l : ℕ) :
      SeriesCuspPolynomialThrough (fun n => kernelPoint a w n l) K := by
    by_cases hl : 1 ≤ t+a+l
    · simp only [kernelPoint,ite_eq_left hl]
      apply series_cusp_polynomial_mul _ _ _ (series_cusp_polynomial_constant _ _)
      simpa only [zero_mul,add_zero] using
        series_cusp_polynomial_affine_shift
          (fun n => formalProfile P Y (((t+a+l-1)::w)++List.replicate n 0))
          K 1 0 (hProfile ((t+a+l-1)::w))
    · simpa only [kernelPoint,ite_eq_right hl] using series_cusp_polynomial_constant 0 K
  have hFixed (i : ℕ) (hi : i < d.length) :
      SeriesCuspPolynomialThrough (kernel d[i]! (d.eraseIdx i)) K := by
    apply series_cusp_polynomial_coefficientSum _ K (hPoint _ _)
    intro n j _
    have hlt : i < (d++List.replicate n 0).length := by
      simp only [List.length_append,List.length_replicate]
      omega
    have he := merger_shifted_profile_coeff_summable P t i j (d++List.replicate n 0) hlt Y hY
    simpa only [kernelPoint,mergerProfile,List.eraseIdx_append_of_lt_length hi,
      List.getElem!_eq_getElem?_getD,List.getElem?_append_left hi,List.cons_append,
      apply_ite,PowerSeries.coeff_C_mul,map_zero] using he
  have hZero : SeriesCuspPolynomialThrough (kernel 0 d) K := by
    apply series_cusp_polynomial_coefficientSum _ K (hPoint _ _)
    intro n j _
    let v := d++List.replicate (n+1) 0
    have hlt : d.length < v.length := by simp [v]
    have hzero : v[d.length]! = 0 := by
      unfold v
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self,
        List.getElem?_replicate_of_lt (by omega),Option.getD_some]
    have herase : v.eraseIdx d.length=d++List.replicate n 0 := by
      unfold v
      rw [List.eraseIdx_append_of_length_le le_rfl,Nat.sub_self]
      simp [List.eraseIdx_replicate]
    have he := merger_shifted_profile_coeff_summable P t d.length j v hlt Y hY
    simpa only [kernelPoint,mergerProfile,hzero,herase,List.cons_append,
      apply_ite,PowerSeries.coeff_C_mul,map_zero] using he
  let B (n : ℕ) : Series := C (A Y)*(1-C 1*PowerSeries.X)⁻¹*
    complexityShift 1 (formalCusp P Y (d.length+n))
  have hB : SeriesCuspPolynomialThrough B K := by
    apply series_cusp_polynomial_mul _ _ _ (series_cusp_polynomial_constant _ _)
    simpa only [Nat.add_comm d.length,zero_mul,add_zero] using
      series_cusp_polynomial_affine_shift (fun n => formalCusp P Y (n+d.length)) K 1 0
        (series_cusp_polynomial_add_markings (formalCusp P Y) d.length K hCusp)
  let M (n : ℕ) : Series :=
    ∑ i ∈ range d.length,C (2*(d[i]!:ℝ)+1)*kernel d[i]! (d.eraseIdx i) n
  have hM : SeriesCuspPolynomialThrough M K := by
    apply series_cusp_polynomial_sum
    intro i hi
    exact series_cusp_polynomial_mul _ _ _ (series_cusp_polynomial_constant _ _)
      (hFixed i (mem_range.mp hi))
  obtain ⟨a,ha,haEval⟩ := series_cusp_polynomial_mul B M K hB hM K le_rfl
  obtain ⟨b,hb,hbEval⟩ := series_cusp_polynomial_mul (fun n => B (n+1)) (kernel 0 d) K
    (series_cusp_polynomial_add_markings B 1 K hB) hZero K le_rfl
  let A : Polynomial ℝ := Polynomial.X-Polynomial.C 1
  have hA : A.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hBa : (b.comp A).natDegree ≤ K :=
    (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hA).trans_eq
      (Nat.mul_one _))).trans hb
  refine ⟨a+Polynomial.X*b.comp A,Polynomial.natDegree_add_le_of_degree_le (by omega) ?_,?_⟩
  · have h : (Polynomial.X*b.comp A).natDegree ≤
        (Polynomial.X:Polynomial ℝ).natDegree+(b.comp A).natDegree :=
      Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_X] at h
    omega
  · intro n
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,haEval]
    have hEq :
        mergerSeries Y (formalHierarchyJet P Y) t (d++List.replicate n 0) =
          PowerSeries.X*(B n*(M n+n • kernel 0 d (n-1))) := by
      rw [mergerSeries_append_zero_cusps Y (formalHierarchyJet P Y) t d n]
      simp only [B,M,kernel,kernelPoint,formalHierarchyJet,shiftVariable,List.cons_append]
      ring
    rw [hEq,show PowerSeries.X=PowerSeries.X^1 by rw [pow_one],PowerSeries.coeff_X_pow_mul,
      mul_add,map_add,nsmul_eq_mul]
    rw [show B n*((n:Series)*kernel 0 d (n-1))=(n:Series)*(B n*kernel 0 d (n-1)) by ring,
      PowerSeries.coeff_natCast_mul]
    congr 1
    by_cases hn : n = 0
    · subst n
      simp
    · have hn' : 1 ≤ n := by omega
      have hcast : (n:ℝ)-1=((n-1:ℕ):ℝ) := by rw [Nat.cast_sub hn',Nat.cast_one]
      simp only [Polynomial.eval_comp,A,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
        hcast,hbEval,Nat.sub_add_cancel hn',nsmul_eq_mul]

end WP.HigherOrder
