import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.FiniteMoment
import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.TypeFirstMean
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.FiniteL1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Topology ENNReal
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.RegularizedHeat.CuspDensePrefix WP.V5.DenseSimple

theorem actual_wp_probability_large_cusp {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (g n : ℕ) (hn : 3≤n) : IsProbabilityMeasure (wpProbability G g n) := by
  have hs : WP.Stable g n := by unfold WP.Stable;omega
  apply wpProbability_isProbabilityMeasure G g n hs
  intro hzero
  have hv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs (by omega)
  rw [cuspVolume,wpVolume,hzero] at hv
  norm_num at hv

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A T) (B : SourceBundle A AC.complete_domain)

include B MI in
theorem actual_finite_cap_fixed_l1 (g : ℕ) (hg : 1≤g)
    (K : ℕ) (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli g i (fun _ => 0) =>
      finiteCapStatistic H K L f X / (i : ℝ)) (wpProbability G g i)) ∧
    Tendsto (fun i => ∫X : G.Moduli g i (fun _ => 0),
      |finiteCapStatistic H K L f X / (i : ℝ) -
        ∑k ∈ Finset.range K, capLimit P k L f| ∂wpProbability G g i)
      atTop (𝓝 0) := by
  let c : ℝ := ∑k ∈ Finset.range K, capLimit P k L f
  let F (i : ℕ) (X : G.Moduli g i (fun _ => 0)) :=
    finiteCapStatistic H K L f X / (i : ℝ)
  have hmean := actual_finite_cap_first_mean H T MI g hg K L hL f hf hf0 C hbound
  have hmean' : Tendsto (fun i => ∫X, F i X ∂wpProbability G g i)
      atTop (𝓝 c) := by
    simpa only [F,c,capLimit,integral_div] using hmean.2
  obtain ⟨U,hU,hSecond⟩ :=
    actual_finite_cap_second_fixed_envelope H T MI A AC B g hg K L hL f hf hf0 C hbound
  have hData : ∀ᶠi in atTop,
      IsProbabilityMeasure (wpProbability G g i) ∧
      Integrable (F i) (wpProbability G g i) ∧
      Integrable (fun X => (F i X)^2) (wpProbability G g i) ∧
      (∫X, (F i X)^2 ∂wpProbability G g i) ≤ U i := by
    filter_upwards [(eventually_ge_atTop (3:ℕ)).mono (fun n hn=>actual_wp_probability_large_cusp (G:=G) g n hn),
      hmean.1,hSecond]
      with i hp hi hsi
    refine ⟨hp,hi.div_const _,?_,?_⟩
    · simpa only [F,div_pow] using hsi.1.div_const ((i : ℝ)^2)
    · simpa only [F,div_pow,integral_div] using hsi.2
  have h2 := WP.V5.NonsimpleL2.centered_square_tendsto_of_upper
    (fun i => wpProbability G g i) F c U (c^2) hmean' hU le_rfl hData
  refine ⟨hData.mono (fun _ hi => hi.2.1),?_⟩
  apply WP.V5.NonsimpleL2.centered_abs_tendsto_of_square
    (fun i => wpProbability G g i) F c h2
  filter_upwards [hData] with i hi
  let : IsProbabilityMeasure (wpProbability G g i) := hi.1
  exact ⟨hi.1,hi.2.1.aestronglyMeasurable,
    (WP.V5.NonsimpleL2.centered_square_integral hi.2.1 hi.2.2.1 c).1⟩

end WP.V5.PositiveFixedSimple
