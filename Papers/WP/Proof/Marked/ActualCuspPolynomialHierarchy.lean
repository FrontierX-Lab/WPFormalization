import Papers.WP.Proof.Marked.CuspCoordinatePath
import Papers.WP.Proof.Marked.CuspPolynomialMerger
import Papers.WP.Proof.Marked.CuspPolynomialHandle
import Papers.WP.Proof.Marked.CuspPolynomialSeparating
import Papers.WP.Proof.Marked.CuspPolynomialDilaton
import Papers.WP.Proof.Marked.CuspPolynomialHighGenus
import Papers.WP.Proof.Marked.CuspPolynomialFormalGenus

/-! The actual triangular hierarchy has the sharp cusp-count degree at
every order. The three profile rows use strict lower orders, followed by
the true dilaton and high-marking KdV updates. -/

noncomputable section
namespace WP.HigherOrder
open Set Finset PowerSeries

set_option maxHeartbeats 900000 in
theorem actual_formal_cusp_polynomial_hierarchy (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (K : ℕ) :
    (∀ d : List ℕ, SeriesCuspPolynomialThrough
      (fun n => formalProfile P Y (d++List.replicate n 0)) K) ∧
    SeriesCuspPolynomialThrough (formalCusp P Y) K ∧
    SeriesCuspPolynomialThrough (formalGenus P Y) K := by
  induction K with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro d i hi
      have he : i=0 := by omega
      subst i
      exact ⟨1,by simp,by intro n; simp only [Polynomial.eval_one,
        PowerSeries.coeff_zero_eq_constantCoeff,formalProfile_constant]⟩
    · intro i hi
      have he : i=0 := by omega
      subst i
      exact ⟨1,by simp,by intro n; simp only [Polynomial.eval_one,
        PowerSeries.coeff_zero_eq_constantCoeff,formalCusp_constant]⟩
    · intro i hi
      have he : i=0 := by omega
      subst i
      exact ⟨1,by simp,by intro n; simp only [Polynomial.eval_one,
        PowerSeries.coeff_zero_eq_constantCoeff,formalGenus_constant]⟩
  | succ K ih =>
    obtain ⟨hP,hC,hG⟩ := ih
    let V := formalHierarchyJet P Y
    have hNextP (d : List ℕ) : SeriesCuspPolynomialThrough
        (fun n => formalProfile P Y (d++List.replicate n 0)) (K+1) := by
      intro k hk
      by_cases hi : k ≤ K
      · exact hP d k hi
      have hk' : k=K+1 := by omega
      subst k
      have hEdge (i t : ℕ) (hi : i < d.length) :
          ∃ q : Polynomial ℝ, q.natDegree ≤ K+1 ∧ ∀ n : ℕ,
            q.eval (n:ℝ) = adjacentCoefficient P Y V (K+1) i
              (beforeCoordinate d i t++List.replicate n 0) := by
        let w := beforeCoordinate d i t
        let u := w.eraseIdx i
        have hw : i < w.length := by simpa only [w,beforeCoordinate_length] using hi
        obtain ⟨a,ha,heA⟩ := mergerSeries_cusp_polynomial P Y hY t K u hP hC
        obtain ⟨b,hb,heB⟩ := nonseparatingSeries_cusp_polynomial_loss_one P Y hY t K u hP hC hG
        obtain ⟨c,hc,heC⟩ := separatingSeries_cusp_polynomial P Y hY t K u hP hC hG
        refine ⟨-(a+b+c),?_,?_⟩
        · rw [Polynomial.natDegree_neg]
          exact Polynomial.natDegree_add_le_of_degree_le
            (Polynomial.natDegree_add_le_of_degree_le ha (by omega)) hc
        · intro n
          have hself : (w++List.replicate n 0)[i]! = t := by
            simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left hw]
            rw [← List.getElem!_eq_getElem?_getD]
            exact beforeCoordinate_self d i t hi
          change Polynomial.eval (n:ℝ) (-(a+b+c)) =
            adjacentCoefficient P Y V (K+1) i (w++List.replicate n 0)
          simp only [Polynomial.eval_neg,Polynomial.eval_add,heA,heB,heC,
            adjacentCoefficient,hself,List.eraseIdx_append_of_lt_length hw,map_add,V,u]
      obtain ⟨q,hq,he⟩ := polynomial_cusp_finset_sum (range d.length) (K+1)
        (fun i n => ∑ t ∈ range d[i]!,
          adjacentCoefficient P Y V (K+1) i (beforeCoordinate d i t++List.replicate n 0))
        (fun i hi => polynomial_cusp_finset_sum (range d[i]!) (K+1)
          (fun t n => adjacentCoefficient P Y V (K+1) i
            (beforeCoordinate d i t++List.replicate n 0))
          (fun t _ => hEdge i t (mem_range.mp hi)))
      refine ⟨q,hq,?_⟩
      intro n
      rw [formalProfile_coefficient_path_rule P Y _ (K+1) (by omega),
        profileAtOrder_append_zero_cusps P Y V (K+1) d n]
      exact he n
    have hNextC : SeriesCuspPolynomialThrough (formalCusp P Y) (K+1) := by
      apply formal_cusp_polynomial_of_shifted_heads P Y hY (K+1)
      intro l
      exact hNextP [l+1]
    have hHigh : SeriesCuspPolynomialThrough (fun n => formalGenus P Y (n+2)) (K+1) := by
      intro j hj
      by_cases he : j ≤ K
      · exact series_cusp_polynomial_add_markings (formalGenus P Y) 2 K hG j he
      have hEq : j=K+1 := by omega
      subst j
      exact formalGenus_high_cusp_polynomial_step P Y K (hNextP [1]) hC hG
    refine ⟨hNextP,hNextC,?_⟩
    apply series_cusp_polynomial_extend_genus_boundary (formalCusp P Y) (formalGenus P Y)
      (K+1) hNextC (formalCusp_constant P Y) hHigh
    intro n j _
    exact congrArg (PowerSeries.coeff j) (V5.formal_genus_descent_all P Y hY n)

end WP.HigherOrder
