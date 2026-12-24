import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.FiniteMoment

/-! Actual finite-type centered L1, derived from the original first and
second moments on the actual normalized WP probability measures. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators ENNReal
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

theorem actual_wp_probability_eventually (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop) :
    ∀ᶠi in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
  filter_upwards [hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 1] with i hi hni
  have hst : Stable (gs i) (ns i) := by unfold Stable;omega
  apply wpProbability_isProbabilityMeasure G (gs i) (ns i) hst
  intro hzero
  have hV := diagonal_volume_pos_nonempty P (gs i) (ns i) hni hst
  rw [←WP.Geometry.cuspVolume_eq_volumeModel P G _ _ hst,cuspVolume,wpVolume,hzero] at hV
  norm_num at hV

include B MI in
theorem actual_finite_cap_centered_l1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (K : ℕ) (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      finiteCapStatistic H K L f X / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |finiteCapStatistic H K L f X / (ns i : ℝ) -
        ∑k ∈ Finset.range K, capLimit P k L f| ∂wpProbability G (gs i) (ns i))
      atTop (𝓝 0) := by
  let c : ℝ := ∑k ∈ Finset.range K, capLimit P k L f
  let F (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) :=
    finiteCapStatistic H K L f X / (ns i : ℝ)
  have hmean := actual_finite_cap_first_mean_dense H T MI gs ns hg hd K L hL f hf C hbound
  have hmean' : Tendsto (fun i => ∫X, F i X ∂wpProbability G (gs i) (ns i))
      atTop (𝓝 c) := by
    simpa only [F,c,capLimit,integral_div] using hmean.2
  obtain ⟨U,hU,hSecond⟩ :=
    actual_finite_cap_second_envelope H T MI A AC B gs ns hg hd K L hL f hf hf0 C hbound
  have hData : ∀ᶠi in atTop,
      IsProbabilityMeasure (wpProbability G (gs i) (ns i)) ∧
      Integrable (F i) (wpProbability G (gs i) (ns i)) ∧
      Integrable (fun X => (F i X)^2) (wpProbability G (gs i) (ns i)) ∧
      (∫X, (F i X)^2 ∂wpProbability G (gs i) (ns i)) ≤ U i := by
    filter_upwards [actual_wp_probability_eventually (G:=G) gs ns hg (cusps_tendsto gs ns hg hd),
      hmean.1,hSecond]
      with i hp hi hsi
    refine ⟨hp,hi.div_const _,?_,?_⟩
    · simpa only [F,div_pow] using hsi.1.div_const ((ns i : ℝ)^2)
    · simpa only [F,div_pow,integral_div] using hsi.2
  have h2 := WP.V5.NonsimpleL2.centered_square_tendsto_of_upper
    (fun i => wpProbability G (gs i) (ns i)) F c U (c^2) hmean' hU le_rfl hData
  refine ⟨hData.mono (fun _ hi => hi.2.1),?_⟩
  apply WP.V5.NonsimpleL2.centered_abs_tendsto_of_square
    (fun i => wpProbability G (gs i) (ns i)) F c h2
  filter_upwards [hData] with i hi
  let : IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := hi.1
  exact ⟨hi.1,hi.2.1.aestronglyMeasurable,
    (WP.V5.NonsimpleL2.centered_square_integral hi.2.1 hi.2.2.1 c).1⟩

end WP.V5.DenseSimple
