import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapScoreCutoff
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapScorePointProcess
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumPoint

/-! Appendix Q.5, on the original WP sample: the physical positive
spectrum and the physical all-mark cap-score point measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open WP.V5.Stage1.PruningRetainedStarComparison

open Set Filter MeasureTheory WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualSourceNoncompact WP.V5.DenseGeometry WP.V5.DenseShifts
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.Spectral.RelativeGeodesic
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

set_option maxHeartbeats 2800000 in
-- The comparison uses the fixed WP source lift and the same spectral graph.
/-- The harmonic-trial inequality compares the full original cap score and
the actual spectral point measure on every prefix of a bounded window. -/
theorem source_dense_spectrum_prefix_ge_cap_scores_without_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (tmax ζ : ℝ≥0) (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) :
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g, ∀ t ≤ tmax,
        let Ξ := sourceDenseSpectrumPoint W hGraph R g (n g) X
        let Y := originalCapScorePoint H X univ
        Y.count ℝ≥0 (nnrealPrefixWindow ((1 - ζ) * t)) ≤ Ξ.count ℝ≥0 (nnrealPrefixWindow t) := by
  have hz₀ : (0 : ℝ) < ζ := by exact_mod_cast hζ₀
  have hz₁ : (ζ : ℝ) < 1 := by exact_mod_cast hζ₁
  obtain ⟨B₁, hB₁, hlim₁, hevt₁⟩ := pruning_spectrum_lower_by_short_cap_scores_without_m1
    A T AC Cuts C MI RG n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ tmax tmax.property ⟨hz₀, hz₁⟩
  obtain ⟨hscale, hsub⟩ := q14_score_scale_and_subcubic_of_sharp_error_scale P n hn
    (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)
  obtain ⟨B₂, hB₂, hlim₂, hevt₂⟩ := pruning_length_contains_bounded_cap_score_of_scale_limits
    T MI n hn hscale hsub (2 * (tmax : ℝ)) (by positivity)
  have hlim : Tendsto (fun g => wpProbability G g (n g) (B₁ g ∪ B₂ g)) atTop (𝓝 0) := by
    have hh := hlim₁.add hlim₂
    rw [add_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun _ => measure_union_le _ _)
  refine ⟨fun g => B₁ g ∪ B₂ g, fun g => (hB₁ g).union (hB₂ g), ?_, ?_⟩
  · simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim)
  filter_upwards [hevt₁, hevt₂, eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g h₁ h₂ hg hng
  intro X hX t ht
  let hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  let l : SL2Lift (sourceDeck (A.model g (n g) X).surface) := sourceLift W g (n g) hs X
  have hn₀ : 0 < n g := by omega
  have hnc := actual_source_cusp_not_compact W g (n g) hs X hn₀
  have ht' : (t : ℝ) ≤ tmax := by exact_mod_cast ht
  have hcount := h₁ X (fun h => hX (Or.inl h)) l (hGraph g (n g) hs X) hnc
    (t : ℝ) ⟨t.property, ht'⟩
  dsimp only at hcount
  have hlo : (1 - (ζ : ℝ)) * (t : ℝ) ≤ 2 * (tmax : ℝ) :=
    mul_le_mul (by linarith only [hz₀]) ht' t.property (by norm_num)
  rw [h₂ X (fun h => hX (Or.inr h)) _ hlo] at hcount
  have hcond : (sourceDenseSpectrumPoint W hGraph R g (n g) X).toMeasure (Iic t) =
      ActualOperator.lowEnergyMeasure l.group (hGraph g (n g) hs X)
        {e | e.val ≤ (t : ℝ) / (physicalP * denseS P g (n g))} :=
    sourceDenseSpectrumPoint_prefix_measure W hGraph R g (n g) hg hng X t
  have hh : ((sourceDenseSpectrumPoint W hGraph R g (n g) X).count ℝ≥0
      (nnrealPrefixWindow t) : ℝ≥0∞) = _ :=
    ((sourceDenseSpectrumPoint W hGraph R g (n g) X).count_spec ℝ≥0
      (nnrealPrefixWindow t)).symm.trans hcond
  rw [← hh] at hcount
  dsimp only
  rw [originalCapScorePoint_prefix_count H hg hng]
  have hlow : (((1 - ζ) * t : ℝ≥0) : ℝ) = (1 - (ζ : ℝ)) * (t : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_sub hζ₁.le, NNReal.coe_one]
  rw [hlow]
  exact_mod_cast hcount

set_option maxHeartbeats 2800000 in
-- The comparison uses the fixed WP source lift and the same spectral graph.
/-- The actual Q.14 comparison now bounds the two point measures of
(18.7). The bounds hold jointly for the entire rescaled prefix window.
Only M.1 enters as a paper-internal premise, via Q.5. -/
theorem source_dense_spectrum_count_sandwich_from_m1_of_sharp_error_scale_of_readout
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W)
    (Ξ : ∀ g n, G.Moduli g n (fun _ => 0) → PointMeasure ℝ≥0)
    (hΞ : ∀ g n, 1 ≤ g → 2 ≤ n → ∀ (hs : WP.Stable g n)
      (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0),
      (Ξ g n X).toMeasure (Iic t) =
        ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
          {e | e.val ≤ (t : ℝ) / (physicalP * denseS P g n)})
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (tmax ζ : ℝ≥0) (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) :
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g, ∀ t ≤ tmax,
        let Ξ := Ξ g (n g) X
        let Y := originalCapScorePoint H X univ
        Y.count ℝ≥0 (nnrealPrefixWindow ((1 - ζ) * t)) ≤ Ξ.count ℝ≥0 (nnrealPrefixWindow t) ∧
          Ξ.count ℝ≥0 (nnrealPrefixWindow t) ≤ Y.count ℝ≥0 (nnrealPrefixWindow ((1 + ζ) * t)) := by
  have hz₀ : (0 : ℝ) < ζ := by exact_mod_cast hζ₀
  have hz₁ : (ζ : ℝ) < 1 := by exact_mod_cast hζ₁
  obtain ⟨B₁, hB₁, hlim₁, hevt₁⟩ := pruning_spectrum_short_cap_score_window_from_m1_of_sharp_error_scale
    A T AC Cuts C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ tmax tmax.property ⟨hz₀, hz₁⟩
  obtain ⟨hscale, hsub⟩ := q14_score_scale_and_subcubic_of_sharp_error_scale P n hn hw
  obtain ⟨B₂, hB₂, hlim₂, hevt₂⟩ := pruning_length_contains_bounded_cap_score_of_scale_limits
    T MI n hn hscale hsub (2 * (tmax : ℝ)) (by positivity)
  have hlim : Tendsto (fun g => wpProbability G g (n g) (B₁ g ∪ B₂ g)) atTop (𝓝 0) := by
    have hh := hlim₁.add hlim₂
    rw [add_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun _ => measure_union_le _ _)
  refine ⟨fun g => B₁ g ∪ B₂ g, fun g => (hB₁ g).union (hB₂ g), ?_, ?_⟩
  · simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim)
  filter_upwards [hevt₁, hevt₂, eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g h₁ h₂ hg hng
  intro X hX t ht
  let hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  let l : SL2Lift (sourceDeck (A.model g (n g) X).surface) := sourceLift W g (n g) hs X
  have hn₀ : 0 < n g := by omega
  have hnc := actual_source_cusp_not_compact W g (n g) hs X hn₀
  have ht' : (t : ℝ) ≤ tmax := by exact_mod_cast ht
  have hcount := h₁ X (fun h => hX (Or.inl h)) l (hGraph g (n g) hs X) hnc
    (t : ℝ) ⟨t.property, ht'⟩
  dsimp only at hcount
  have hlo : (1 - (ζ : ℝ)) * (t : ℝ) ≤ 2 * (tmax : ℝ) :=
    mul_le_mul (by linarith only [hz₀]) ht' t.property (by norm_num)
  have hhi : (1 + (ζ : ℝ)) * (t : ℝ) ≤ 2 * (tmax : ℝ) :=
    mul_le_mul (by linarith only [hz₁]) ht' t.property (by norm_num)
  have hy₁ := h₂ X (fun h => hX (Or.inr h)) _ hlo
  have hy₂ := h₂ X (fun h => hX (Or.inr h)) _ hhi
  rw [hy₁, hy₂] at hcount
  have hcond : (Ξ g (n g) X).toMeasure (Iic t) =
      ActualOperator.lowEnergyMeasure l.group (hGraph g (n g) hs X)
        {e | e.val ≤ (t : ℝ) / (physicalP * denseS P g (n g))} :=
    hΞ g (n g) hg hng hs X t
  have hh : ((Ξ g (n g) X).count ℝ≥0
      (nnrealPrefixWindow t) : ℝ≥0∞) = _ :=
    ((Ξ g (n g) X).count_spec ℝ≥0
      (nnrealPrefixWindow t)).symm.trans hcond
  rw [← hh] at hcount
  dsimp only
  rw [originalCapScorePoint_prefix_count H hg hng, originalCapScorePoint_prefix_count H hg hng]
  have hlow : (((1 - ζ) * t : ℝ≥0) : ℝ) = (1 - (ζ : ℝ)) * (t : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_sub hζ₁.le, NNReal.coe_one]
  have hupp : (((1 + ζ) * t : ℝ≥0) : ℝ) = (1 + (ζ : ℝ)) * (t : ℝ) := rfl
  rw [hlow, hupp]
  exact ⟨by exact_mod_cast hcount.1, by exact_mod_cast hcount.2⟩

/-- The original PS pointwise readout. -/
theorem source_dense_spectrum_count_sandwich_from_m1_of_sharp_error_scale
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (tmax ζ : ℝ≥0) (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) :
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g, ∀ t ≤ tmax,
        let Ξ := sourceDenseSpectrumPoint W hGraph R g (n g) X
        let Y := originalCapScorePoint H X univ
        Y.count ℝ≥0 (nnrealPrefixWindow ((1 - ζ) * t)) ≤ Ξ.count ℝ≥0 (nnrealPrefixWindow t) ∧
          Ξ.count ℝ≥0 (nnrealPrefixWindow t) ≤ Y.count ℝ≥0 (nnrealPrefixWindow ((1 + ζ) * t)) := by
  exact source_dense_spectrum_count_sandwich_from_m1_of_sharp_error_scale_of_readout
    A T AC Cuts B W hGraph (sourceDenseSpectrumPoint W hGraph R)
    (fun g n hg hn _ X t => sourceDenseSpectrumPoint_prefix_measure W hGraph R g n hg hn X t)
    C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ tmax ζ hζ₀ hζ₁

/-- The actual Q.14 comparison now bounds the two point measures of
(18.7). The bounds hold jointly for the entire rescaled prefix window.
Only M.1 enters as a paper-internal premise, via Q.5. -/
theorem source_dense_spectrum_count_sandwich_from_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (tmax ζ : ℝ≥0) (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) : type_of% (
      source_dense_spectrum_count_sandwich_from_m1_of_sharp_error_scale A T AC Cuts B W hGraph R C MI RG hm1 n hn
        (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)
        C₀ C₁ c hC₀ hC₁ hc hcδ tmax ζ hζ₀ hζ₁
  ) :=
  source_dense_spectrum_count_sandwich_from_m1_of_sharp_error_scale A T AC Cuts B W hGraph R C MI RG hm1 n hn
    (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)
    C₀ C₁ c hC₀ hC₁ hc hcδ tmax ζ hζ₀ hζ₁

end WP.V5.Stage1.PruningCapScoreComparison
