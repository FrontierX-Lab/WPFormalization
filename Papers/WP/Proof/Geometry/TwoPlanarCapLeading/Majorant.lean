import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.SingleCap
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.CauchyEvaluation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.ActualBoundaryGraph

def capSeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (R : Fin 2→ℝ) : PowerSeries ℝ :=
  boundarySeries P G 0 1 (fun _ => R 0)*boundarySeries P G 0 1 (fun _ => R 1)

lemma capSeries_eq_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (R : Fin 2→ℝ) :
    capSeries P G R=capProductSeries P G 2 (fun _ => 1) (fun i _ => R i) := by
  simp only [capSeries,capProductSeries,Fin.prod_univ_two]

def majorantSeries (P : PsiTheory) (L0 : ℝ) : PowerSeries ℝ := PowerSeries.mk (singleCapMajorant P L0)
def twoCapMajorant (P : PsiTheory) (L0 : ℝ) (k : ℕ) : ℝ :=
  PowerSeries.coeff k (majorantSeries P L0*majorantSeries P L0)

lemma single_majorant_nonneg (P : PsiTheory) (L0 : ℝ) (k : ℕ) : 0≤ singleCapMajorant P L0 k := by
  unfold singleCapMajorant
  split_ifs with hk
  · have hw : 0≤ primitivePlanarWeight P k := by
      simpa only [show k-2+2=k by omega] using primitive_planar_weight_nonneg P (k-2)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hw) (pow_nonneg Analysis.xCritical_pos_parameter.le _)
  · exact le_rfl

lemma two_cap_majorant_nonneg (P : PsiTheory) (L0 : ℝ) (k : ℕ) : 0≤ twoCapMajorant P L0 k :=
  coeff_mul_nonnegative _ _ (fun i => by simpa only [majorantSeries,PowerSeries.coeff_mk] using single_majorant_nonneg P L0 i)
    (fun i => by simpa only [majorantSeries,PowerSeries.coeff_mk] using single_majorant_nonneg P L0 i) k

/-- A TRUE summable convolution majorant for the two degree-one caps,
constructed from their already proved endpoint sum, without Manin–Zograf. -/
lemma two_cap_majorant_summable (P : PsiTheory) (L0 : ℝ) : Summable (twoCapMajorant P L0) := by
  unfold twoCapMajorant
  have hA : HasSum (fun k => PowerSeries.coeff k (majorantSeries P L0)*(1 : ℝ)^k)
      (∑'k,singleCapMajorant P L0 k) := by
    simpa only [majorantSeries,PowerSeries.coeff_mk,one_pow,mul_one] using (single_cap_majorant_summable P L0).hasSum
  have hpos : ∀k,0≤ PowerSeries.coeff k (majorantSeries P L0) := by
    intro k
    simpa only [majorantSeries,PowerSeries.coeff_mk] using single_majorant_nonneg P L0 k
  have hh := formal_cauchy_hasSum _ _ 1 _ _ (by norm_num) hpos hpos hA hA
  simpa only [one_pow,mul_one] using hh.summable

lemma two_cap_term_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L0 : ℝ) (R : Fin 2→ℝ) (hR : ∀i,R i∈Icc (0 : ℝ) L0)
    (x : ℝ) (hx : x∈Icc (0 : ℝ) xCritical) (k : ℕ) :
    0≤ PowerSeries.coeff k (capSeries P G R)*x^k ∧
      PowerSeries.coeff k (capSeries P G R)*x^k≤ twoCapMajorant P L0 k := by
  have he : PowerSeries.coeff k (capSeries P G R)*x^k=
      ∑q∈Finset.HasAntidiagonal.antidiagonal k,
        (boundaryCoefficient P G 0 1 (fun _ => R 0) q.1*x^q.1)*
          (boundaryCoefficient P G 0 1 (fun _ => R 1) q.2*x^q.2) := by
    rw [capSeries,PowerSeries.coeff_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    have hdeg := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    simp only [boundarySeries,PowerSeries.coeff_mk]
    rw [←hdeg,pow_add]
    ring
  rw [he]
  constructor
  · exact Finset.sum_nonneg (fun q _ => mul_nonneg
      (single_cap_term_bound P G L0 _ x (hR 0) hx q.1).1
      (single_cap_term_bound P G L0 _ x (hR 1) hx q.2).1)
  · rw [twoCapMajorant,PowerSeries.coeff_mul]
    apply Finset.sum_le_sum
    intro q _
    have h0 := single_cap_term_bound P G L0 _ x (hR 0) hx q.1
    have h1 := single_cap_term_bound P G L0 _ x (hR 1) hx q.2
    simp only [majorantSeries,PowerSeries.coeff_mk]
    exact mul_le_mul h0.2 h1.2 h1.1 (h0.1.trans h0.2)

/-- Literal double-cap value is the product of the SAME-G one-cap values;
finite Cauchy summation and endpoint domination prove the equality. -/
lemma two_cap_value_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L0 : ℝ) (R : Fin 2→ℝ) (hR : ∀i,R i∈Icc (0 : ℝ) L0)
    (x : ℝ) (hx : x∈Icc (0 : ℝ) xCritical) :
    capProductValue P G 2 (fun _ => 1) (fun i _ => R i) x=
      capProductValue P G 1 (fun _ => 1) (fun _ _ => R 0) x*
        capProductValue P G 1 (fun _ => 1) (fun _ _ => R 1) x := by
  have hs (i : Fin 2) : Summable (fun k => boundaryCoefficient P G 0 1 (fun _ => R i) k*x^k) :=
    Summable.of_nonneg_of_le (fun k => (single_cap_term_bound P G L0 _ x (hR i) hx k).1)
      (fun k => (single_cap_term_bound P G L0 _ x (hR i) hx k).2) (single_cap_majorant_summable P L0)
  have hpos (i : Fin 2) (k : ℕ) : 0≤ PowerSeries.coeff k (boundarySeries P G 0 1 (fun _ => R i)) := by
    have hh := single_cap_term_bound P G L0 _ xCritical (hR i) ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩ k
    simp only [boundarySeries,PowerSeries.coeff_mk]
    exact nonneg_of_mul_nonneg_left hh.1 (pow_pos Analysis.xCritical_pos_parameter k)
  have hA (i : Fin 2) : HasSum (fun k => PowerSeries.coeff k (boundarySeries P G 0 1 (fun _ => R i))*x^k)
      (∑'k,boundaryCoefficient P G 0 1 (fun _ => R i) k*x^k) := by
    simpa only [boundarySeries,PowerSeries.coeff_mk] using (hs i).hasSum
  have hh := formal_cauchy_hasSum _ _ x _ _ hx.1 (hpos 0) (hpos 1) (hA 0) (hA 1)
  simpa only [capProductValue,capProductSeries,Fin.prod_univ_two,Fin.prod_univ_one,
    boundarySeries,PowerSeries.coeff_mk] using hh.tsum_eq

lemma two_cap_value_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (L0 : ℝ) :
    ∃M : ℝ,0< M ∧ ∀R : Fin 2→ℝ,(∀i,R i∈Icc (0 : ℝ) L0) → ∀x∈Icc (0 : ℝ) xCritical,
      0≤ capProductValue P G 2 (fun _ => 1) (fun i _ => R i) x ∧
        capProductValue P G 2 (fun _ => 1) (fun i _ => R i) x≤ M := by
  obtain ⟨M,hM,hbound⟩ := single_cap_value_bound P G L0
  refine ⟨M*M,mul_pos hM hM,?_⟩
  intro R hR x hx
  rw [two_cap_value_product P G L0 R hR x hx]
  exact ⟨mul_nonneg (hbound _ (hR 0) x hx).1 (hbound _ (hR 1) x hx).1,
    mul_le_mul (hbound _ (hR 0) x hx).2 (hbound _ (hR 1) x hx).2
      (hbound _ (hR 1) x hx).1 hM.le⟩

end WP.V5.Stage1.TwoPlanarCaps
