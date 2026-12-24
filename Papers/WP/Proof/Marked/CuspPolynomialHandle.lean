import Papers.WP.Proof.Marked.CuspPolynomialSums
import Papers.WP.Proof.HigherOrder.RecursiveHandle

/-! The original nonseparating row spends one full coefficient order, and
its remaining cusp degree follows from the earlier profile and scalar orders. -/

noncomputable section
namespace WP.HigherOrder
open Set Finset PowerSeries

set_option maxHeartbeats 500000 in
theorem nonseparatingSeries_cusp_polynomial_loss_one (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Icc 0 y₀) (t K : ℕ) (d : List ℕ)
    (hProfile : ∀ w : List ℕ, SeriesCuspPolynomialThrough
      (fun n => formalProfile P Y (w++List.replicate n 0)) K)
    (hCusp : SeriesCuspPolynomialThrough (formalCusp P Y) K)
    (hGenus : SeriesCuspPolynomialThrough (formalGenus P Y) K) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ K ∧ ∀ n : ℕ,
      q.eval (n:ℝ) = PowerSeries.coeff (K+1)
        (nonseparatingSeries Y (formalHierarchyJet P Y) t (d++List.replicate n 0)) := by
  let F (n l : ℕ) : Series := C (weight Y l)*∑ u ∈ range (t+l-1),
    complexityShift 1 (formalProfile P Y (contractionProfile t (d++List.replicate n 0) l u))
  have hF (l : ℕ) : SeriesCuspPolynomialThrough (fun n => F n l) K := by
    apply series_cusp_polynomial_mul _ _ _ (series_cusp_polynomial_constant _ _)
    apply series_cusp_polynomial_sum
    intro u _
    simpa only [zero_mul,add_zero,contractionProfile,List.cons_append] using
      series_cusp_polynomial_affine_shift
        (fun n => formalProfile P Y ((contractionProfile t d l u)++List.replicate n 0))
        K 1 0 (hProfile (contractionProfile t d l u))
  have hK : SeriesCuspPolynomialThrough (fun n => coefficientSum (F n)) K := by
    apply series_cusp_polynomial_coefficientSum F K hF
    intro n i _
    simpa only [F,PowerSeries.coeff_C_mul] using
      handle_shifted_profile_coeff_summable P t i (d++List.replicate n 0) Y hY
  let V (n : ℕ) := complexityShift 1 (formalCusp P Y (d.length+n+2))
  let G (n : ℕ) := formalGenus P Y (d.length+n+1)
  have hV : SeriesCuspPolynomialThrough V K := by
    have he (n : ℕ) : d.length+n+2=n+(d.length+2) := by omega
    simpa only [V,he,zero_mul,add_zero] using series_cusp_polynomial_affine_shift
      (fun n => formalCusp P Y (n+(d.length+2))) K 1 0
      (series_cusp_polynomial_add_markings _ _ _ hCusp)
  have hG : SeriesCuspPolynomialThrough G K := by
    have he (n : ℕ) : d.length+n+1=n+(d.length+1) := by omega
    simpa only [G,he] using series_cusp_polynomial_add_markings _ (d.length+1) K hGenus
  let S : Series := C (2*A Y)*(1-C 1*PowerSeries.X)⁻¹
  let R (n : ℕ) := S*V n*G n*coefficientSum (F n)
  have hR : SeriesCuspPolynomialThrough R K :=
    series_cusp_polynomial_mul _ _ _
      (series_cusp_polynomial_mul _ _ _
        (series_cusp_polynomial_mul _ _ _ (series_cusp_polynomial_constant _ _) hV) hG) hK
  obtain ⟨q,hq,he⟩ := hR K le_rfl
  refine ⟨q,hq,?_⟩
  intro n
  rw [he]
  have hEq : nonseparatingSeries Y (formalHierarchyJet P Y) t (d++List.replicate n 0) =
      PowerSeries.X*R n := by
    simp only [nonseparatingSeries,formalHierarchyJet,List.length_append,List.length_replicate,
      R,V,G,S,shiftVariable,F,contractionProfile]
    ring
  rw [hEq]
  simpa only [pow_one] using (PowerSeries.coeff_X_pow_mul (R n) 1 K).symm

end WP.HigherOrder
