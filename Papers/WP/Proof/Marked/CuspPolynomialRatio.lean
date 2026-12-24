import Papers.WP.Proof.Marked.CuspPolynomialSeries
import Papers.WP.Proof.HigherOrder.Triangular

/-! In a separating ratio, the topology loss leaves its exact unused degree
budget for the large component. -/

noncomputable section
namespace WP.HigherOrder
open Finset

theorem series_cusp_polynomial_constant (F : Series) (K : ℕ) :
    SeriesCuspPolynomialThrough (fun _ => F) K := by
  intro i _
  exact ⟨Polynomial.C (PowerSeries.coeff i F),by simp,fun _ => Polynomial.eval_C⟩

theorem series_cusp_polynomial_product {ι : Type*} (s : Finset ι) (F : ι → ℕ → Series) (K : ℕ)
    (hF : ∀ j ∈ s, SeriesCuspPolynomialThrough (F j) K) :
    SeriesCuspPolynomialThrough (fun n => ∏ j ∈ s,F j n) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [prod_empty] using series_cusp_polynomial_constant 1 K
  | insert j s hj ih =>
    simp only [prod_insert hj]
    exact series_cusp_polynomial_mul (F j) _ K (hF j (mem_insert_self _ _))
      (ih fun i hi => hF i (mem_insert_of_mem hi))

/-- The actual ratio with a fixed removed marking set starts in its original
loss order. Each later coefficient has cusp degree at most the order minus
that loss. -/
theorem ratioSeries_cusp_polynomial_loss (Y : ℝ) (F : HierarchyJet)
    (X : ℕ → Series) (p j s K : ℕ) (hs : s ≤ p) (hLoss : 2*j+s ≤ K)
    (hC : ∀ a < 2*j+s,
      SeriesCuspPolynomialThrough (fun n => F.cusp (p-s+a+n)) (K-(2*j+s)))
    (hG : ∀ b < j,
      SeriesCuspPolynomialThrough (fun n => F.genus (p+2*b+n)) (K-(2*j+s)))
    (hX : SeriesCuspPolynomialThrough X (K-(2*j+s))) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ K-(2*j+s) ∧ ∀ n : ℕ,
      q.eval (n:ℝ) = PowerSeries.coeff K (ratioSeries Y F (p+n) j s * X n) := by
  let r := 2*j+s
  let L := K-r
  let C (n : ℕ) : Series := ∏ a ∈ range r,
    complexityShift (r-a) (F.cusp (p+n-s+a)) *
      (1-PowerSeries.C ((r-a:ℕ):ℝ)*PowerSeries.X)⁻¹
  let G (n : ℕ) : Series := ∏ b ∈ range j,F.genus (p+n+2*b)
  have hC' : SeriesCuspPolynomialThrough C L := by
    apply series_cusp_polynomial_product
    intro a ha
    have ha' := mem_range.mp ha
    have hEq (n : ℕ) : p+n-s+a=p-s+a+n := by omega
    simp only [hEq]
    apply series_cusp_polynomial_mul
    · simpa only [zero_mul,add_zero] using series_cusp_polynomial_affine_shift
        (fun n => F.cusp (p-s+a+n)) L ((r:ℝ)-(a:ℝ)) 0 (hC a ha')
    · exact series_cusp_polynomial_constant _ L
  have hG' : SeriesCuspPolynomialThrough G L := by
    apply series_cusp_polynomial_product
    intro b hb
    simp only [show ∀ n : ℕ,p+n+2*b=p+2*b+n by intro; omega]
    exact hG b (mem_range.mp hb)
  let R (n : ℕ) : Series := (PowerSeries.C (A Y))^r*C n*G n*X n
  have hR : SeriesCuspPolynomialThrough R L :=
    series_cusp_polynomial_mul _ _ L
      (series_cusp_polynomial_mul _ _ L
        (series_cusp_polynomial_mul _ _ L (series_cusp_polynomial_constant _ L) hC') hG') hX
  obtain ⟨q,hq,he⟩ := hR (K-r) le_rfl
  refine ⟨q,hq,?_⟩
  intro n
  rw [he]
  have hEq : ratioSeries Y F (p+n) j s*X n = PowerSeries.X^r*R n := by
    change (PowerSeries.C (A Y)*PowerSeries.X)^r*C n*G n*X n = _
    rw [mul_pow]
    unfold R
    ring
  rw [hEq,PowerSeries.coeff_X_pow_mul']
  simp only [ite_eq_left (show r ≤ K by exact hLoss)]

end WP.HigherOrder
