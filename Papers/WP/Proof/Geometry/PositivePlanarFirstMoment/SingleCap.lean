import Papers.WP.Proof.Coefficients.V5CompactCapRoot.Cauchy
import Papers.WP.Proof.Coefficients.V5CapFunctional.Planar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.PositivePlanar
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.CompactCapRoot WP.V5.Stage1.MovingRoot
open WP.V5.CoefficientsVolume.PlanarCap

/-- The already proved genus-zero endpoint sum supplies the actual one-cap
majorant directly. No fixed-genus Manin--Zograf asymptotic is required. -/
def singleCapMajorant (P : PsiTheory) (L0 : ℝ) (k : ℕ) : ℝ :=
  if 2≤ k then Real.exp (L0/2)*primitivePlanarWeight P k*xCritical^k else 0

lemma single_cap_majorant_summable (P : PsiTheory) (L0 : ℝ) :
    Summable (singleCapMajorant P L0) := by
  apply (summable_nat_add_iff 2).mp
  convert cap_majorant_summable P L0 xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩ using 1
  funext k
  simp only [singleCapMajorant,ite_eq_left (show 2≤ k+2 by omega)]

lemma single_cap_term_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L0 L x : ℝ) (hL : L∈Icc (0 : ℝ) L0) (hx : x∈Icc (0 : ℝ) xCritical) (k : ℕ) :
    0≤ boundaryCoefficient P G 0 1 (fun _ => L) k*x^k ∧
    boundaryCoefficient P G 0 1 (fun _ => L) k*x^k≤ singleCapMajorant P L0 k := by
  by_cases hk : 2≤ k
  · have he : k-2+2=k := by omega
    have hc := CapFunctional.first_boundary_cap_coefficient P G L hL.1 (k-2)
    rw [he] at hc
    rw [hc,singleCapMajorant,ite_eq_left hk]
    have hm := cap_term_norm_bound P G L L0 xCritical hL Analysis.xCritical_pos_parameter.le
      (k-2) (x:ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
    have hn : 0≤ capCoefficient P G L (k-2)*x^k :=
      mul_nonneg (cap_coefficient_nonneg P G L _) (pow_nonneg hx.1 _)
    refine ⟨hn,?_⟩
    simpa only [capTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (cap_coefficient_nonneg P G L _),norm_pow,abs_of_nonneg hx.1,he] using hm
  · have hz := CapFunctional.first_boundary_low_coefficients P G L k (by omega)
    simp only [hz,zero_mul,singleCapMajorant,ite_eq_right hk,le_refl,true_and]

lemma single_cap_value_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L0 : ℝ) :
    ∃M : ℝ,0< M ∧ ∀L∈Icc (0 : ℝ) L0,∀x∈Icc (0 : ℝ) xCritical,
      0≤ capProductValue P G 1 (fun _ => 1) (fun _ _ => L) x ∧
      capProductValue P G 1 (fun _ => 1) (fun _ _ => L) x≤ M := by
  refine ⟨(∑' k,singleCapMajorant P L0 k)+1,?_,?_⟩
  · have hm : 0≤∑' k,singleCapMajorant P L0 k := by
      apply tsum_nonneg
      intro k
      unfold singleCapMajorant
      split_ifs with hk
      · have hw : 0≤ primitivePlanarWeight P k := by
          simpa only [show k-2+2=k by omega] using primitive_planar_weight_nonneg P (k-2)
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hw) (pow_nonneg Analysis.xCritical_pos_parameter.le _)
      · exact le_rfl
    linarith
  · intro L hL x hx
    unfold capProductValue capProductSeries
    rw [Fin.prod_univ_one]
    simp only [boundarySeries,PowerSeries.coeff_mk]
    have hm := single_cap_majorant_summable P L0
    have hs : Summable (fun k => boundaryCoefficient P G 0 1 (fun _ => L) k*x^k) :=
      Summable.of_nonneg_of_le (fun k => (single_cap_term_bound P G L0 L x hL hx k).1)
        (fun k => (single_cap_term_bound P G L0 L x hL hx k).2) hm
    exact ⟨tsum_nonneg (fun k => (single_cap_term_bound P G L0 L x hL hx k).1),
      (hs.tsum_le_tsum (fun k => (single_cap_term_bound P G L0 L x hL hx k).2) hm).trans (by linarith)⟩

end WP.V5.Stage1.PositivePlanar
