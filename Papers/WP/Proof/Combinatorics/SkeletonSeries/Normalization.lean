import Papers.WP.Proof.Combinatorics.SkeletonSeries.CuspSum
import Papers.WP.Proof.Combinatorics.V5GraphLabels

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators
universe u v
namespace WP.V5.Stage1.SkeletonSeries
open WP.External WP.Task2.CoefficientsWindows

/-- Raw actual exponential volumes are the EXACT rescaling of the source
P-normalized boundary series, including every unstable zero prefix. The
constant exponent is signed for genus-zero/degree-zero boundary types. -/
theorem rawBoundarySeries_rescale (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (L : Fin p → ℝ) :
    rawBoundarySeries P G g p L=
      PowerSeries.C ((2*Real.pi^2)^((3*(g : ℤ)+(p : ℤ)-3))) *
        PowerSeries.rescale (2*Real.pi^2) (BoundaryGraph.boundarySeries P G g p L) := by
  ext j
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale]
  by_cases hs : Stable g (p+j)
  · simp only [rawBoundarySeries,PowerSeries.coeff_mk,BoundaryGraph.boundarySeries,
      BoundaryGraph.boundaryCoefficient,ite_eq_left hs]
    have hP : (2*Real.pi^2 : ℝ)≠0 := by positivity
    have hd : (dimension g (p+j) : ℤ)=(3*(g : ℤ)+(p : ℤ)-3)+(j : ℤ) := by
      rw [GraphLabels.dimension_int g (p+j) hs,Nat.cast_add]
      ring
    have hpow : (2*Real.pi^2)^(dimension g (p+j))=
        (2*Real.pi^2)^((3*(g : ℤ)+(p : ℤ)-3))*(2*Real.pi^2)^j := by
      rw [←zpow_natCast,hd,zpow_add₀ hP,zpow_natCast]
    rw [hpow]
    have hj : (j.factorial : ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp
  · simp only [rawBoundarySeries,PowerSeries.coeff_mk,BoundaryGraph.boundarySeries,
      BoundaryGraph.boundaryCoefficient,ite_eq_right hs,mul_zero]

lemma product_zpow_sum {I : Type*} [Fintype I] (P : ℝ) (hP : P≠0) (e : I → ℤ) :
    (∏ i, P^(e i))=P^(∑ i, e i) := by
  classical
  have h : ∀ s : Finset I, (∏ i ∈ s, P^(e i))=P^(∑ i ∈ s, e i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,zpow_add₀ hP]
  exact h Finset.univ

/-- The exact original P-dimension normalization for a COMPLETE product.
No analytic domain, limiting estimate or component stability is assumed:
unstable terms are already zero in both literal series. -/
theorem raw_product_coeff (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {q : ℕ} (a p : Fin q → ℕ) (L : ∀ i, Fin (p i) → ℝ) (n : ℕ) :
    PowerSeries.coeff n (∏ i, rawBoundarySeries P G (a i) (p i) (L i))=
      (2*Real.pi^2)^((3*(∑ i, (a i : ℤ))+(∑ i, (p i : ℤ))+(n : ℤ)-3*(q : ℤ)))*
        PowerSeries.coeff n (∏ i, BoundaryGraph.boundarySeries P G (a i) (p i) (L i)) := by
  classical
  simp_rw [rawBoundarySeries_rescale]
  rw [Finset.prod_mul_distrib]
  have hC : (∏ i : Fin q, PowerSeries.C ((2*Real.pi^2)^((3*(a i : ℤ)+(p i : ℤ)-3))))=
      PowerSeries.C (∏ i : Fin q, (2*Real.pi^2)^((3*(a i : ℤ)+(p i : ℤ)-3))) :=
    (map_prod (PowerSeries.C (R:=ℝ)) _ Finset.univ).symm
  have hR : (∏ i : Fin q, PowerSeries.rescale (2*Real.pi^2) (BoundaryGraph.boundarySeries P G (a i) (p i) (L i)))=
      PowerSeries.rescale (2*Real.pi^2) (∏ i : Fin q, BoundaryGraph.boundarySeries P G (a i) (p i) (L i)) :=
    (map_prod (PowerSeries.rescale (2*Real.pi^2)) _ Finset.univ).symm
  rw [hC,hR,PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale]
  have hP : (2*Real.pi^2 : ℝ)≠0 := by positivity
  rw [product_zpow_sum _ hP]
  have he : (∑ i : Fin q, (3*(a i : ℤ)+(p i : ℤ)-3))+(n : ℤ)=
      3*(∑ i, (a i : ℤ))+(∑ i, (p i : ℤ))+(n : ℤ)-3*(q : ℤ) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  calc
    _ = ((2*Real.pi^2)^(∑ i : Fin q, (3*(a i : ℤ)+(p i : ℤ)-3))*(2*Real.pi^2)^n)*
        PowerSeries.coeff n (∏ i, BoundaryGraph.boundarySeries P G (a i) (p i) (L i)) := by ring
    _ = _ := by rw [←zpow_natCast (2*Real.pi^2) n,←zpow_add₀ hP,he]

end WP.V5.Stage1.SkeletonSeries
