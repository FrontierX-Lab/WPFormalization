import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.FiniteCaps
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Growth
import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.AllGenusFiniteAllocation
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.SignedMean

/-! Actual finite-cusp-type first moments at the critical density.
Only the established fixed-type density theorem is consumed; all source
expectations and finite truncations are the original curve statistics. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit

theorem fixed_cap_density_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (k : ℕ) (hk : 2 ≤ k) (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) :
    TendstoUniformlyOn (fun i t => planarAllocationDensity P (gs i) (ns i) k t / (ns i : ℝ))
      (criticalPlanarAllocationDensity P k) atTop (Icc (0 : ℝ) L) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  obtain ⟨N,hN⟩ := all_genus_finite_allocation_dense_uniform P G k hk L hL eps heps
  filter_upwards [hg.eventually_ge_atTop 2,(cusps_tendsto gs ns hg hd).eventually_ge_atTop N,
    hd.eventually_ge_atTop (N : ℝ)] with i hgi hni hdi
  intro t ht
  simpa only [Real.dist_eq,abs_sub_comm] using hN (gs i) hgi (ns i) hni hdi t ht

theorem fixed_cap_weighted_density_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (k : ℕ) (hk : 2 ≤ k)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    Tendsto (fun i => ∫t in Icc (0 : ℝ) L,
      f t*t*(planarAllocationDensity P (gs i) (ns i) k t / (ns i : ℝ))) atTop
      (𝓝 (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P k t)) := by
  have hu := fixed_cap_density_uniform P G k hk gs ns hg hd L hL
  have hcont (i : ℕ) : Continuous
      (fun t => planarAllocationDensity P (gs i) (ns i) k t / (ns i : ℝ)) := by
    unfold planarAllocationDensity oneBoundaryEnd boundaryVolumeModel
    fun_prop
  have hc := hu.continuousOn (Frequently.of_forall (fun i => (hcont i).continuousOn))
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have htarget : ∀ t ∈ Icc (0 : ℝ) L,
      ‖criticalPlanarAllocationDensity P k t‖ ≤ max 1 B := by
    intro t ht
    exact (hB ⟨t,ht,rfl⟩).trans (le_max_right _ _)
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show max 1 B < max 1 B+1 by linarith) htarget
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => max 1 C*max 1 L*(max 1 B+1))
  · exact Eventually.of_forall (fun i =>
      (hf.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable).mul
        (hcont i).aestronglyMeasurable)
  · filter_upwards [hb] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_mul
      (mul_le_mul ((hbound t ht).trans (le_max_right _ _))
        (ht.2.trans (le_max_right _ _)) ht.1 (by positivity))
      (hi t ht) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hu.tendsto_at ht).const_mul (f t*t)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
theorem actual_fixed_cap_first_mean_dense (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (k : ℕ) (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    Tendsto (fun i => (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      typeSum H X k L f ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ)) atTop
      (𝓝 (if 2 ≤ k then ∫t in Icc (0 : ℝ) L,
        f t*t*criticalPlanarAllocationDensity P k t else 0)) := by
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk]
    apply (fixed_cap_weighted_density_limit P G k hk gs ns hg hd L hL f hf C hbound).congr'
    filter_upwards [hg.eventually_ge_atTop 2,
      (cusps_tendsto gs ns hg hd).eventually_ge_atTop k] with i hgi hni
    rw [typeSum_signed_mean H T MI hgi k hk hni L f hf C hbound,
      ←integral_const_mul,←integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by unfold planarAllocationDensity;ring)
  · have hz (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) : typeSum H X k L f = 0 :=
      typeSum_zero_of_unstable H X k (Or.inl (by omega)) L f
    simp only [hz,integral_zero,zero_div,ite_eq_right hk]
    exact tendsto_const_nhds

include T MI in
theorem actual_finite_cap_first_mean_dense (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (K : ℕ) (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠ i in atTop, Integrable (finiteCapStatistic H K L f)
      (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      finiteCapStatistic H K L f X ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ)) atTop
      (𝓝 (∑k ∈ Finset.range K, if 2 ≤ k then ∫t in Icc (0 : ℝ) L,
        f t*t*criticalPlanarAllocationDensity P k t else 0)) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hg.eventually_ge_atTop 2] with i hi
    exact integrable_finsetSum _ (fun k _ => typeSum_integrable H T MI hi k L f hf C hbound)
  · have ht := tendsto_finsetSum (Finset.range K) (fun k _ =>
      actual_fixed_cap_first_mean_dense H T MI gs ns hg hd k L hL f hf C hbound)
    apply ht.congr'
    filter_upwards [hg.eventually_ge_atTop 2] with i hi
    change _ = (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      (∑ k ∈ Finset.range K, typeSum H X k L f) ∂wpProbability G (gs i) (ns i)) /
        (ns i : ℝ)
    rw [integral_finsetSum _
      (fun k _ => typeSum_integrable H T MI hi k L f hf C hbound),Finset.sum_div]

end WP.V5.DenseSimple
