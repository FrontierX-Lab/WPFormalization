import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.FiniteMoment
import Papers.WP.Proof.Spectral.ActualCuspDenseWaist.CriticalJacobianIntegral

/-! Exhaustion of the SAME critical simple density by original stable
cusp types. The dominating density is supplied by its actual cap series. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators
universe u v
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist

theorem critical_cap_nonnegative (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (if 2 ≤ k then criticalPlanarAllocationDensity P k t else 0) := by
  split_ifs with hk
  · unfold criticalPlanarAllocationDensity
    exact mul_nonneg (mul_nonneg
      (pow_nonneg (div_nonneg Analysis.xCritical_pos_parameter.le (by positivity)) _)
      (boundaryFactor_pos _ _).le)
      (div_nonneg (oneBoundaryEnd_nonneg P G 0 k (by unfold WP.Stable;omega) t ht)
        (by positivity))
  · exact le_rfl

def partialCriticalDensity (P : PsiTheory) (K : ℕ) (t : ℝ) : ℝ :=
  ∑k ∈ Finset.range K, if 2 ≤ k then criticalPlanarAllocationDensity P k t else 0

theorem partialCriticalDensity_bounds (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ partialCriticalDensity P K t ∧
      partialCriticalDensity P K t ≤ criticalPlanarDensity P G t := by
  have hs := critical_allocation_hasSum P G t ht
  refine ⟨Finset.sum_nonneg (fun k _ => critical_cap_nonnegative P G k t ht),?_⟩
  rw [←hs.tsum_eq]
  exact hs.summable.sum_le_tsum (Finset.range K)
    (fun k _ => critical_cap_nonnegative P G k t ht)

theorem critical_cap_prefix_integral_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (L : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) L)) :
    Tendsto (fun K => ∑k ∈ Finset.range K, capLimit P k L f) atTop
      (𝓝 (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)) := by
  have hFull := critical_jacobian_test_integrable P G L f hJac
  have hm (k : ℕ) : Measurable (fun t =>
      f t*t*(if 2 ≤ k then criticalPlanarAllocationDensity P k t else 0)) := by
    by_cases hk : 2 ≤ k
    · simp only [ite_eq_left hk]
      have hb : Continuous (fun t : ℝ => boundaryFactor y₀ t) := by
        simpa only [Function.comp_def,id] using boundaryFactor_joint_continuous.comp
          ((continuous_const : Continuous (fun _ : ℝ =>
            (⟨y₀,⟨y₀_pos.le,le_rfl⟩⟩ : Icc (0 : ℝ) y₀))).prodMk continuous_id)
      have hc : Continuous (criticalPlanarAllocationDensity P k) := by
        have he : Continuous (oneBoundaryEnd P 0 k) := by
          unfold oneBoundaryEnd boundaryVolumeModel
          fun_prop
        exact (continuous_const.mul hb).mul (he.div_const _)
      exact (hf.mul measurable_id).mul hc.measurable
    · simp only [ite_eq_right hk,mul_zero]
      exact measurable_const
  have hInt (k : ℕ) : IntegrableOn (fun t =>
      f t*t*(if 2 ≤ k then criticalPlanarAllocationDensity P k t else 0)) (Icc (0 : ℝ) L) := by
    apply Integrable.mono' hFull (hm k).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hs := critical_allocation_hasSum P G t ht.1
    have hle := hs.summable.le_tsum k (fun j _ => critical_cap_nonnegative P G j t ht.1)
    rw [hs.tsum_eq] at hle
    rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (mul_nonneg (hf0 _) ht.1) (critical_cap_nonnegative P G k t ht.1))]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg (hf0 _) ht.1)
  have hDCT : Tendsto (fun K => ∫t in Icc (0 : ℝ) L,
      f t*t*partialCriticalDensity P K t) atTop
      (𝓝 (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun t => f t * t*criticalPlanarDensity P G t)
    · intro K
      unfold partialCriticalDensity
      simp_rw [Finset.mul_sum]
      exact (Finset.measurable_sum _ (fun k _ => hm k)).aestronglyMeasurable
    · exact hFull
    · intro K
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hb := partialCriticalDensity_bounds P G K t ht.1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (hf0 _) ht.1) hb.1)]
      exact mul_le_mul_of_nonneg_left hb.2 (mul_nonneg (hf0 _) ht.1)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (critical_allocation_hasSum P G t ht.1).tendsto_sum_nat.const_mul (f t*t)
  apply hDCT.congr
  intro K
  unfold partialCriticalDensity
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => hInt k)]
  apply Finset.sum_congr rfl
  intro k _
  unfold capLimit
  split_ifs <;> simp

end WP.V5.DenseSimple
