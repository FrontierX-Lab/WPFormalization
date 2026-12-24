import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.AllAllocationDensityLimit
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.SignedMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The all-k dense endpoint is consumed by the original actual WP curve
sum. Arbitrary finite or diverging genus sequences are allowed, with only
eventual g>=2. The sphere/torus MI exceptions are not absorbed. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma full_planar_density_length_continuous (P : PsiTheory) (g n : ℕ) :
    Continuous (fun L => planarCutDensity P g n L / (n : ℝ)) := by
  simp_rw [planarCutDensity_eq_allocation_sum, Finset.sum_div]
  apply continuous_finsetSum
  intro k _
  by_cases hk : 2 ≤ k
  · simp only [ite_eq_left hk]
    unfold planarAllocationDensity oneBoundaryEnd boundaryVolumeModel
    fun_prop
  · simp only [ite_eq_right hk, zero_div]
    exact continuous_const

theorem all_genus_full_density_dense_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, N ≤ n →
      (N : ℝ) ≤ (n : ℝ) / (g : ℝ) → ∀ L ∈ Icc (0 : ℝ) L₀,
        |planarCutDensity P g n L / (n : ℝ) - criticalPlanarDensity P G L| < eps := by
  classical
  by_contra hnot
  have hbad : ∀ N : ℕ, ∃ g : ℕ, 2 ≤ g ∧ ∃ n : ℕ, N ≤ n ∧
      (N : ℝ) ≤ (n : ℝ) / (g : ℝ) ∧ ∃ L : ℝ, L ∈ Icc (0 : ℝ) L₀ ∧
        eps ≤ |planarCutDensity P g n L / (n : ℝ) - criticalPlanarDensity P G L| := by
    simpa only [not_exists, not_forall, not_imp, exists_prop, not_lt] using hnot
  choose gs hgp ns hns hd Ls hLs herr using hbad
  have hn : Tendsto ns atTop atTop := tendsto_atTop_mono (fun j => hns j) tendsto_id
  have hden : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => hd j) tendsto_natCast_atTop_atTop
  have ht := all_genus_full_planar_density_moving_limit P G gs ns hgp hn hden L₀ hL₀ Ls hLs
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp ht eps heps).exists
  exact (not_lt_of_ge (herr j)) (by simpa only [Real.dist_eq, sub_zero] using hj)

theorem all_genus_full_density_uniform_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    TendstoUniformlyOn (fun j L => planarCutDensity P (gs j) (ns j) L / (ns j : ℝ))
      (criticalPlanarDensity P G) atTop (Icc (0 : ℝ) L₀) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  obtain ⟨N, hN⟩ := all_genus_full_density_dense_uniform P G L₀ hL₀ eps heps
  filter_upwards [hgp, hn.eventually_ge_atTop N, hd.eventually_ge_atTop (N : ℝ)] with j hj hnj hdj
  intro L hL
  simpa only [Real.dist_eq, abs_sub_comm] using hN (gs j) hj (ns j) hnj hdj L hL

lemma all_genus_planar_weighted_integral_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ t ∈ Icc (0 : ℝ) L₀, |f t| ≤ C) :
    Tendsto (fun j => ∫ t in Icc (0 : ℝ) L₀,
      f t * t * planarCutDensity P (gs j) (ns j) t / (ns j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) L₀, f t * t * criticalPlanarDensity P G t)) := by
  have hu := all_genus_full_density_uniform_limit P G gs ns hgp hn hd L₀ hL₀
  have hc := hu.continuousOn (Frequently.of_forall (fun j =>
    (full_planar_density_length_continuous P (gs j) (ns j)).continuousOn))
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have htarget : ∀ t ∈ Icc (0 : ℝ) L₀, ‖criticalPlanarDensity P G t‖ ≤ max 1 B := by
    intro t ht
    exact (hB ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show max 1 B < max 1 B + 1 by linarith) htarget
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => (max 1 C * max 1 L₀) * (max 1 B + 1))
  · exact Eventually.of_forall (fun j => by
      have hm : AEStronglyMeasurable (fun t => (f t * t) *
          (planarCutDensity P (gs j) (ns j) t / (ns j : ℝ)))
          (volume.restrict (Icc (0 : ℝ) L₀)) :=
        (hf.mul measurable_id).aestronglyMeasurable.mul
          (full_planar_density_length_continuous P (gs j) (ns j)).aestronglyMeasurable
      simpa only [mul_div_assoc] using hm)
  · filter_upwards [hb] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have htbound : |t| ≤ max 1 L₀ := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (le_max_right _ _)
    rw [mul_div_assoc, norm_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (mul_le_mul ((hC t ht).trans (le_max_right _ _)) htbound
      (abs_nonneg _) (by positivity)) (hj t ht) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [mul_div_assoc] using (hu.tendsto_at ht).const_mul (f t * t)

lemma dense_ratio_of_zero_genus_ratio (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop := by
  have hr : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hz, ?_⟩
    filter_upwards [hgp, hn.eventually_ge_atTop 1] with j hj hnj
    change (0 : ℝ) < (gs j : ℝ) / (ns j : ℝ)
    exact div_pos (by exact_mod_cast (show 0 < gs j by omega))
      (by exact_mod_cast (show 0 < ns j by omega))
  have ht := tendsto_inv_nhdsGT_zero.comp hr
  simpa only [Function.comp_def, inv_div] using ht

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

theorem all_genus_full_planar_wp_first_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ t ∈ Icc (0 : ℝ) L₀, |f t| ≤ C) :
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), planarSum H X L₀ f
      ∂wpProbability G (gs j) (ns j)) / (ns j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) L₀, f t * t * criticalPlanarDensity P G t)) := by
  apply (all_genus_planar_weighted_integral_limit P G gs ns hgp hn hd L₀ hL₀ f hf C hC).congr'
  filter_upwards [hgp] with j hj
  rw [planarSum_signed_mean H T MI hj L₀ f hf C hC, integral_div]

theorem theta_zero_full_planar_wp_first_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ t ∈ Icc (0 : ℝ) L₀, |f t| ≤ C) :
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), planarSum H X L₀ f
      ∂wpProbability G (gs j) (ns j)) / (ns j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) L₀, f t * t * criticalPlanarDensity P G t)) :=
  all_genus_full_planar_wp_first_mean H T MI gs ns hgp hn
    (dense_ratio_of_zero_genus_ratio gs ns hgp hn hz) L₀ hL₀ f hf C hC

end WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
