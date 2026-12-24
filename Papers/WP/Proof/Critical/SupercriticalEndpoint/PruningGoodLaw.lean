import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningExclusionLaw
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSize

/-! The three exceptional events in the deterministic part of Q.2 can be
excluded together on the original Weil–Petersson sequence. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.CommonBoundary
open WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open scoped ENNReal Topology

universe u v w z

/-- Use one common choice of (K, u, δ) before sampling. Outside one
negligible exceptional set there are no competing cuts, no large planar
waists at the ratio threshold and no oversized short caps. -/
theorem q_pruning_measurable_exclusion
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / gs i) atTop atTop)
    (C₁ c : ℝ) (hC₁ : 8 ≤ C₁) (hc : 0 < c) (hcδ : 2 * Real.pi * c < 1) :
    let K := fun i => qWaistCutoff (gs i) (ns i) C₁
    let u := fun i => qWaistRatio (gs i) (ns i) C₁ c
    let δ := fun i => qPruningLength (ns i)
    ∃ E : (i : ℕ) → Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop,
        0 < u i ∧ 2 * Real.pi * u i * K i < δ i ∧ δ i < 2 * Real.arsinh 1 ∧
        ∀ X ∉ E i,
          X ∉ physicalCommonBoundaryCompetingEvent A (gs i) (ns i) (u i) ∧
          X ∉ qLongWaistEvent H (gs i) (ns i) (K i) (u i) ∧
          X ∉ qOversizedCapEvent H (gs i) (ns i) (K i) (δ i) := by
  dsimp only
  have hn : Tendsto ns atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hg
    filter_upwards [hg.eventually_ge_atTop 1, hd.eventually_ge_atTop 1] with i hgi hratio
    have hpos : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i from hgi)
    have hle : (gs i : ℝ) ≤ ns i := by
      simpa only [one_mul] using (le_div_iff₀ hpos).mp hratio
    exact_mod_cast hle
  let K := fun i => qWaistCutoff (gs i) (ns i) C₁
  let δ := fun i => qPruningLength (ns i)
  let F := fun i => qOversizedCapEvent H (gs i) (ns i) (K i) (δ i)
  obtain ⟨E, hE, hlim, hsub⟩ :=
    q_pruning_joint_measurable_exclusion A T AC Cuts MI RG gs ns hg hn hd C₁ c hC₁ hc hcδ
  have hlimF := qOversizedCap_probability_tendsto_zero H T MI gs ns hg hn C₁ (by linarith)
  have hlimSum := hlim.add hlimF
  rw [add_zero] at hlimSum
  refine ⟨fun i => E i ∪ F i, fun i => (hE i).union
    (qOversizedCapEvent_measurable H (gs i) (ns i) (K i) (δ i)), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimSum
      (Eventually.of_forall (fun _ => zero_le))
    exact Eventually.of_forall (fun _ => measure_union_le _ _)
  · filter_upwards [hsub] with i hi
    refine ⟨hi.1, hi.2.1, hi.2.2.1, ?_⟩
    intro X hX
    exact ⟨fun h => hX (Or.inl (hi.2.2.2 (Or.inl h))),
      fun h => hX (Or.inl (hi.2.2.2 (Or.inr h))), fun h => hX (Or.inr h)⟩

end WP.V5.EndpointCuts
