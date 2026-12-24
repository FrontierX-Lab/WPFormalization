import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.SignedMean
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.UniformCount

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositivePlanar.Weighted
open Set Filter MeasureTheory WP.External WP.RandomGeometry

/-- Bounded Borel testing of the actual all-allocation physical densities.
The dominating bound is produced from the proved uniform density limit. -/
lemma weighted_density_integral_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0< lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤ L0) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L0,|f t|≤ C) :
    Tendsto (fun j => ∫t in Icc 0 L0,f t*t*planarCutDensity P (gs j) (ns j) t/(gs j : ℝ)) atTop
      (𝓝 (∫t in Icc 0 L0,f t*t*positivePlanarDensity P G lam t)) := by
  have hu := planar_jacobian_uniform P G gs ns hg lam hlam hd L0 hL0
  have hc := hu.continuousOn (Frequently.of_forall fun j =>
    (planar_jacobian_continuous P (gs j) (ns j)).continuousOn)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have htarget : ∀t∈Icc (0 : ℝ) L0,‖t*positivePlanarDensity P G lam t‖≤ max 1 B := by
    intro t ht
    exact (hB ⟨t,ht,rfl⟩).trans (le_max_right _ _)
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show max 1 B< max 1 B+1 by linarith) htarget
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => max 1 C*(max 1 B+1))
  · exact Eventually.of_forall fun j => by
      have hm : AEStronglyMeasurable
          (fun t => f t*(t*planarCutDensity P (gs j) (ns j) t/(gs j : ℝ)))
          (volume.restrict (Icc 0 L0)) := hf.aestronglyMeasurable.mul
        (planar_jacobian_continuous P (gs j) (ns j)).aestronglyMeasurable
      simpa only [mul_div_assoc,mul_assoc] using hm
  · filter_upwards [hb] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have he : f t*t*planarCutDensity P (gs j) (ns j) t/(gs j : ℝ)=
        f t*(t*planarCutDensity P (gs j) (ns j) t/(gs j : ℝ)) := by ring
    rw [he,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul ((hbound t ht).trans (le_max_right _ _)) (hj t ht)
      (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [mul_div_assoc,mul_assoc] using (hu.tendsto_at ht).const_mul (f t)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include T MI in
/-- Terminal actual planar weighted first mean for every bounded Borel
physical test. Only eventual genus/cusp facts derived from the source
regime are used; no full-sequence Stable or g≥2 premise is imposed. -/
theorem planar_weighted_first_mean (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0< lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤ L0) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L0,|f t|≤ C) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),planarSum H X L0 f
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop
      (𝓝 (∫t in Icc 0 L0,f t*t*positivePlanarDensity P G lam t)) := by
  have ht := weighted_density_integral_limit P G gs ns hg lam hlam hd L0 hL0 f hf C hbound
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 2] with j hgj
  rw [planarSum_signed_mean H T MI hgj L0 f hf C hbound,integral_div]

end WP.V5.Stage1.PositivePlanar.Weighted
