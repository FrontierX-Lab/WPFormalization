import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Evaluation
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.CauchyEvaluation

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open Set WP.External
open scoped BigOperators

/-- The genuine one-vertex boundary EGF evaluated at a real cusp weight. -/
def singleBoundaryValue (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (L : Fin p → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, boundaryCoefficient P G g p L n * x^n

lemma marked_real_hasSum (P : PsiTheory) (g p : ℕ) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun n => realCoeff (iteratedDeriv p (Phi P g)) n * x^n) (markedF P g p x) := by
  have hs := Complex.reCLM.hasSum (marked_generating_hasSum P g p (x : ℂ)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2))
  change HasSum (fun n => (coeff (iteratedDeriv p (Phi P g)) n * (x : ℂ)^n).re) (markedF P g p x) at hs
  simpa only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,realCoeff] using hs

lemma single_boundary_hasSum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (hp : 1 ≤ p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun n => boundaryCoefficient P G g p L n * x^n) (singleBoundaryValue P G g p L x) := by
  have hm := (marked_real_hasSum P g p x hx).summable.mul_left (boundaryBudget L)
  have hs : Summable (fun n => boundaryCoefficient P G g p L n * x^n) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg
      (boundary_coefficient_sandwich P G g p hp L hL n).1 (pow_nonneg hx.1 n)) ?_ hm
    intro n
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (boundary_coefficient_sandwich P G g p hp L hL n).2.2 (pow_nonneg hx.1 n)
  exact hs.hasSum

lemma boundary_product_hasSum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p a : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (hp : ∀ i, 1 ≤ p i) (hL : ∀ i t, 0 ≤ L i t) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun n => PowerSeries.coeff n (∏ i, boundarySeries P G (a i) (p i) (L i)) * x^n)
      (∏ i, singleBoundaryValue P G (a i) (p i) (L i) x) := by
  apply formal_product_hasSum Finset.univ _ _ x hx.1
  · intro i _ n
    simpa only [boundarySeries,PowerSeries.coeff_mk] using
      (boundary_coefficient_sandwich P G (a i) (p i) (hp i) (L i) (hL i) n).1
  · intro i _
    simpa only [boundarySeries,PowerSeries.coeff_mk] using
      single_boundary_hasSum P G (a i) (p i) (hp i) (L i) (hL i) x hx

/-- Evaluation of the formal graph is exactly the finite sum of products of
its actual WP vertex EGFs, not merely a formal coefficient comparison. -/
lemma allocated_boundary_value_products (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (A : Finset (Fin b → ℕ))
    (hp : ∀ i, 1 ≤ p i) (hL : ∀ i t, 0 ≤ L i t) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    allocatedBoundaryValue P G p L A x =
      ∑ a ∈ A, ∏ i, singleBoundaryValue P G (a i) (p i) (L i) x := by
  apply (allocated_boundary_hasSum P G p L A hp hL x hx).unique
  have hs := hasSum_sum (fun a (_ha : a ∈ A) => boundary_product_hasSum P G p a L hp hL x hx)
  simpa only [allocatedBoundarySeries,map_sum,Finset.sum_mul] using hs

end WP.V5.Stage1.BoundaryGraph
