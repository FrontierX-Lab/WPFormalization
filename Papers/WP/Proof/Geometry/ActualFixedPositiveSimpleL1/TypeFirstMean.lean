import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.TypeMean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Topology
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.RegularizedHeat.CuspDensePrefix WP.V5.DenseSimple

theorem fixed_cap_weighted_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (k : ℕ) (hk : 2 ≤ k)
    (g : ℕ)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    Tendsto (fun i => ∫t in Icc (0 : ℝ) L,
      f t*t*(planarAllocationDensity P g i k t / (i : ℝ))) atTop
      (𝓝 (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P k t)) := by
  have hu := fixed_allocation_density_uniform P G g k hk L hL
  have hcont (i : ℕ) : Continuous
      (fun t => planarAllocationDensity P g i k t / (i : ℝ)) := by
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

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- Actual finite planar cusp types have genuine first moments at every
fixed positive genus, including genus one. -/
theorem actual_cap_first_mean (g : ℕ) (hg : 1≤g)
    (k : ℕ) (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f)
    (hf0 : ∀t,0≤f t) (C : ℝ) (hbound : ∀t∈Icc (0:ℝ) L,|f t|≤C) :
    (∀ᶠn in atTop,Integrable (fun X : G.Moduli g n (fun _=>0) => typeSum H X k L f)
      (wpProbability G g n)) ∧
    Tendsto (fun n : ℕ => (∫X : G.Moduli g n (fun _=>0),typeSum H X k L f
      ∂wpProbability G g n)/(n:ℝ)) atTop (𝓝 (capLimit P k L f)) := by
  have hsimple := (WP.V5.FixedSimple.all_genus_simple_jacobian_mean H T MI (fun _=>g) id
    tendsto_id (tendsto_const_div_atTop_nhds_zero_nat (g:ℝ)) L hL f hf
    (by
      apply Integrable.mono' (integrable_const (max 1 C*max 1 L))
        (hf.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      change ‖f t*t‖ ≤ max 1 C*max 1 L
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_mul ((hbound t ht).trans (le_max_right _ _))
        (ht.2.trans (le_max_right _ _)) ht.1 (by positivity))).1
  refine ⟨?_,?_⟩
  · filter_upwards [hsimple] with n hni
    apply Integrable.mono' hni (typeSum_real_measurable H T MI hg k L f hf).aestronglyMeasurable
    exact Eventually.of_forall (fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤typeSum H X k L f from
        Finset.sum_nonneg (fun _ _=>hf0 _))]
      have hc : typeSum H X k L f≤finiteCapStatistic H (k+1) L f X := by
        unfold finiteCapStatistic
        have hm : k∈Finset.range (k+1) := Finset.mem_range.mpr (by omega)
        exact Finset.single_le_sum (fun i _ => show 0≤typeSum H X i L f from
          Finset.sum_nonneg (fun _ _=>hf0 _)) hm
      exact hc.trans (finiteCapStatistic_le_original_simple H (k+1) L f hf0 X))
  · by_cases hk : 2≤k
    · rw [capLimit,ite_eq_left hk]
      have ht := fixed_cap_weighted_limit P G k hk g L hL f hf C hbound
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (k+3)] with n hn
      rw [type_nonnegative_mean H T MI hg (by omega) k hk (by omega) L f hf hf0,
        ←integral_const_mul,←integral_div]
      apply integral_congr_ae
      exact Eventually.of_forall (fun t=>by unfold planarAllocationDensity;ring)
    · have hz (n : ℕ) (X : G.Moduli g n (fun _=>0)) : typeSum H X k L f=0 :=
        typeSum_zero_of_unstable H X k (Or.inl (by omega)) L f
      simp only [hz,capLimit,ite_eq_right hk,integral_zero,zero_div]
      exact tendsto_const_nhds

include MI in
theorem actual_finite_cap_first_mean (g : ℕ) (hg : 1≤g)
    (K : ℕ) (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f)
    (hf0 : ∀t,0≤f t) (C : ℝ) (hbound : ∀t∈Icc (0:ℝ) L,|f t|≤C) :
    (∀ᶠn in atTop,Integrable (finiteCapStatistic H K L f) (wpProbability G g n)) ∧
    Tendsto (fun n : ℕ => (∫X : G.Moduli g n (fun _=>0),finiteCapStatistic H K L f X
      ∂wpProbability G g n)/(n:ℝ)) atTop (𝓝 (∑k∈Finset.range K,capLimit P k L f)) := by
  have hall := fun k => actual_cap_first_mean H T MI g hg k L hL f hf hf0 C hbound
  have he : ∀ᶠn in atTop,∀k∈Finset.range K,
      Integrable (fun X : G.Moduli g n (fun _=>0)=>typeSum H X k L f) (wpProbability G g n) :=
    (eventually_all_finset _).mpr (fun k _=>(hall k).1)
  refine ⟨he.mono (fun _ hi=>integrable_finsetSum _ hi),?_⟩
  have ht := tendsto_finsetSum (Finset.range K) (fun k _=>(hall k).2)
  apply ht.congr'
  filter_upwards [he] with n hn
  unfold finiteCapStatistic
  rw [integral_finsetSum _ hn,Finset.sum_div]

end WP.V5.PositiveFixedSimple
