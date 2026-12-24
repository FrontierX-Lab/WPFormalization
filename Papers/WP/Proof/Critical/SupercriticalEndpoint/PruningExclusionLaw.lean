import Papers.WP.Proof.Critical.SupercriticalEndpoint.Exclusion
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Limit
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningLength

/-! A single exceptional event for the Q.1 and Q.4 exclusions at the
prescribed pruning cutoffs of Appendix Q.2. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.CommonBoundary
open WP.V5.EndpointWaists WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open scoped ENNReal Topology

private theorem qPruningCutoffs (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    {C₁ c a : ℝ} (hC₁ : 8 ≤ C₁) (hc : 0 < c) (ha : 0 < a)
    (hcδ : 2 * Real.pi * c < 1) :
    ∀ᶠ i in atTop, qWaistRatio (gs i) (ns i) C₁ c ∈ Ioc (0 : ℝ)
        (a * denseEpsilon (gs i) (ns i)) ∧
      2 * Real.pi * qWaistRatio (gs i) (ns i) C₁ c *
        qWaistCutoff (gs i) (ns i) C₁ < qPruningLength (ns i) ∧
      qPruningLength (ns i) < 2 * Real.arsinh 1 := by
  have hC : 0 < C₁ := by linarith
  have hcollar : 0 < 2 * Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by norm_num))
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hn))
  filter_upwards [hg.eventually_ge_atTop 1, hn.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (max 1 (c / a)),
    hlog.eventually_gt_atTop (2 * Real.arsinh 1)⁻¹] with i hgi hni hL hlarge
  let L := Real.log ((ns i : ℝ) + 2)
  have hLone : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hε : 0 < denseEpsilon (gs i) (ns i) := by
    have hx := general_planar_saddle_mem (gs i) (ns i) hgi hni
    exact sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hK : 0 < qWaistCutoff (gs i) (ns i) C₁ := by
    unfold qWaistCutoff
    positivity
  have hu : qWaistRatio (gs i) (ns i) C₁ c =
      c * denseEpsilon (gs i) (ns i) / (C₁ * L ^ 2) := by
    unfold qWaistRatio qWaistCutoff
    change c * L⁻¹ / (C₁ * L / denseEpsilon (gs i) (ns i)) = _
    field_simp [hLpos.ne', hC.ne', hε.ne']
  refine ⟨⟨by rw [hu]; positivity, ?_⟩, ?_, ?_⟩
  · rw [hu]
    have hsmall : c ≤ a * L := by
      have h : c ≤ L * a := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hL)
      rwa [mul_comm] at h
    have hden : L ≤ C₁ * L ^ 2 := by
      calc
        L ≤ L ^ 2 := by nlinarith
        _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    apply (div_le_iff₀ (by positivity : 0 < C₁ * L ^ 2)).mpr
    calc
      _ ≤ (a * (C₁ * L ^ 2)) * denseEpsilon (gs i) (ns i) :=
        mul_le_mul_of_nonneg_right (hsmall.trans (mul_le_mul_of_nonneg_left hden ha.le)) hε.le
      _ = _ := by ring
  · unfold qWaistRatio qPruningLength
    rw [mul_assoc, div_mul_cancel₀ _ hK.ne', ← mul_assoc]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hcδ (inv_pos.mpr hLpos)
  · change L⁻¹ < 2 * Real.arsinh 1
    exact (inv_lt_comm₀ hLpos hcollar).mpr hlarge

universe u v w z

/-- On the original Weil–Petersson sequence one measurable negligible
event covers both exclusions, with the same ratio threshold in Q.1 and Q.4. -/
theorem q_pruning_joint_measurable_exclusion
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / gs i) atTop atTop)
    (C₁ c : ℝ) (hC₁ : 8 ≤ C₁) (hc : 0 < c) (hcδ : 2 * Real.pi * c < 1) :
    let K := fun i => qWaistCutoff (gs i) (ns i) C₁
    let u := fun i => qWaistRatio (gs i) (ns i) C₁ c
    ∃ E : (i : ℕ) → Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop,
        0 < u i ∧ 2 * Real.pi * u i * K i < qPruningLength (ns i) ∧
        qPruningLength (ns i) < 2 * Real.arsinh 1 ∧
        physicalCommonBoundaryCompetingEvent A (gs i) (ns i) (u i) ∪
          qLongWaistEvent H (gs i) (ns i) (K i) (u i) ⊆ E i := by
  dsimp only
  let K := fun i => qWaistCutoff (gs i) (ns i) C₁
  let u := fun i => qWaistRatio (gs i) (ns i) C₁ c
  let F := fun i => qLongWaistEvent H (gs i) (ns i) (K i) (u i)
  obtain ⟨a, ha, hQ1⟩ := original_q_common_boundary_measurable_exclusion A T AC Cuts MI RG
  have hcut := qPruningCutoffs gs ns hg hn hC₁ hc ha hcδ
  obtain ⟨E, hE, hlim, hsub⟩ := hQ1 gs ns hg hd u (hcut.mono fun _ hi => hi.1)
  have hlimF := qLongWaistEvent_probability_tendsto_zero H T MI gs ns hg hn C₁ c hC₁ hc
  have hlimSum := hlim.add hlimF
  rw [add_zero] at hlimSum
  refine ⟨fun i => E i ∪ F i, fun i => (hE i).union
    (qLongWaistEvent_measurable H (gs i) (ns i) (K i) (u i)), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimSum
      (Eventually.of_forall (fun _ => zero_le))
    exact Eventually.of_forall (fun _ => measure_union_le _ _)
  · filter_upwards [hcut, hsub] with i hi hsubi
    exact ⟨hi.1.1, hi.2.1, hi.2.2, union_subset_union hsubi Subset.rfl⟩

end WP.V5.EndpointCuts
