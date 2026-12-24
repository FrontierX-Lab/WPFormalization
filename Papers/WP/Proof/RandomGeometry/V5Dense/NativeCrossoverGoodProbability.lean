import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverConcentration
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverDeletion

/-! Cubic-band acceptance after first- and second-moment concentration.
The actual failed-cap count and the actual nested count are tested on
the same WP sample and do not need any independence. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicThin WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts

private theorem real_tail_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) (hf : AEMeasurable f μ) (m r d : ℝ) (hm : 0 < m) (hr : 0 ≤ r) (hd : 0 < d)
    (h : (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal (r*m)) :
    μ.real {x | ENNReal.ofReal (d*m) ≤ f x} ≤ r/d := by
  have hThreshold : 0 < d*m := mul_pos hd hm
  have hMark := meas_ge_le_lintegral_div (μ:=μ) hf
    (ENNReal.ofReal_ne_zero_iff.mpr hThreshold) ENNReal.ofReal_ne_top
  have hMark' := hMark.trans (show (∫⁻ x, f x ∂μ) / ENNReal.ofReal (d*m) ≤
      ENNReal.ofReal (r*m) / ENNReal.ofReal (d*m) by gcongr)
  rw [← ENNReal.ofReal_div_of_pos hThreshold,
    show r*m/(d*m) = r/d by field_simp [hm.ne',hd.ne']] at hMark'
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMark').trans_eq (ENNReal.toReal_ofReal (by positivity))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T)
  (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
local notation "M" g:max => G.Moduli g (n g) (fun _ => 0)
local notation "μ" g:max => wpProbability G g (n g)
local notation "C" g:max X:max => NativeCrossoverCandidates A hc T (β g) X

include Slices MI C₀ in
/-- The original WP mean lower-bounds the retained actual good caps with
probability tending to one. The only error input is the first moment of
the actual rejected list on these same samples. -/
theorem native_crossover_good_caps_fraction_ae (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W₀ hs)
    (bad : ∀ g (X : M g), C g X → Prop) (δ : ℝ) (hδ : 0 < δ) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hρ₀ : ∀ᶠ g in atTop, 0 ≤ ρ g)
    (hBad : ∀ᶠ g in atTop,
      let B (X : M g) := ((nativeCrossoverFailures A hc T (β g) X (bad g X)).card:ℝ≥0∞)
      let m := ∫ X : M g, (originalCrossoverCapCount H X:ℝ) ∂μ g
      AEMeasurable B (μ g) ∧ (∫⁻ X, B X ∂μ g) ≤ ENNReal.ofReal (ρ g*m)) :
    let m g := ∫ X : M g, (originalCrossoverCapCount H X:ℝ) ∂μ g
    ∃ E : ∀ g, Set (M g), (∀ g, MeasurableSet (E g)) ∧
      Tendsto (fun g => (μ g).real (E g)) atTop (𝓝 1) ∧
      ∀ᶠ g in atTop, ∀ X ∈ E g,
        (1-δ)*m g ≤ ((nativeCrossoverGood A hc T (β g) X (bad g X)).card:ℝ) := by
  intro m
  let Z (g : ℕ) (X : M g) := (Fintype.card (C g X):ℝ)
  let N (g : ℕ) (X : M g) := (Fintype.card (NativeCrossoverNestedCandidates A hc T (β g) X):ℝ≥0∞)
  let B (g : ℕ) (X : M g) := ((nativeCrossoverFailures A hc T (β g) X (bad g X)).card:ℝ≥0∞)
  let Q₀ (g : ℕ) : Set (M g) := {X | (δ/4:ℝ) ≤ |Z g X/m g-1|}
  let Q₁ (g : ℕ) : Set (M g) := {X | ENNReal.ofReal (δ/4*m g) ≤ N g X}
  let Q₂ (g : ℕ) := toMeasurable (μ g) {X | ENNReal.ofReal (δ/4*m g) ≤ B g X}
  let ready g := 17 ≤ g
  have hQB (g : ℕ) : (μ g).real (Q₂ g) = (μ g).real {X | ENNReal.ofReal (δ/4*m g) ≤ B g X} := by
    simp only [Q₂,measureReal_def,measure_toMeasurable]
  let Q g : Set (M g) := if ready g then Q₀ g ∪ Q₁ g ∪ Q₂ g else univ
  have hStable (g : ℕ) (hg : 17≤g) : WP.Stable g (n g) := by unfold WP.Stable; omega
  have h11 (g : ℕ) (hg : 17≤g) : (g,n g) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 (g : ℕ) (hg : 17≤g) : (g,n g) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  have hNlaw (g : ℕ) (hg : 17≤g) := native_crossover_nested_count_mean_eq A hc T (β g) W₀ Slices MI
    (hStable g hg) (hLabels g _) (h11 g hg) (h20 g hg)
  have hZmeas (g : ℕ) (hg : 17≤g) : Measurable (Z g) := by
    have hZ := (native_crossover_cap_count_mean_eq A hc T (β g) W₀ Slices MI
      (hStable g hg) (by omega) (hLabels g _) (h11 g hg) (h20 g hg)).1
    simpa only [ENNReal.toReal_natCast] using hZ.ennreal_toReal
  have hReady : ∀ᶠ g in atTop, ready g := eventually_ge_atTop 17
  have hm : Tendsto m atTop atTop :=
    original_crossover_cap_count_mean_tendsto_atTop H T MI n hn c hcubic₀ hcubic
  have hQ₀ : Tendsto (fun g => (μ g).real (Q₀ g)) atTop (𝓝 0) :=
    native_crossover_cap_count_concentration A hc T W₀ Slices MI C₀ n β hn c hcubic₀ hcubic
      hLabels (δ/4) (by positivity)
  have hQ₁ : Tendsto (fun g => (μ g).real (Q₁ g)) atTop (𝓝 0) := by
    obtain ⟨a,ha,hA⟩ := original_crossover_nested_path_mean_le_cap_mean T MI n hn c hcubic₀ hcubic
    have ht : Tendsto (fun g => (a*(crossoverCapLength g)^2)/(δ/4)) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_div] using
        ((crossover_cap_length_tendsto_zero.pow 2).const_mul a).div_const (δ/4)
    refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ ht
    filter_upwards [hA,hReady,hm.eventually_gt_atTop 0] with g hA hg hp
    apply real_tail_of_lintegral_le (μ g) (N g) (hNlaw g hg).1.aemeasurable (m g)
      (a*(crossoverCapLength g)^2) (δ/4) hp (by positivity) (by positivity)
    rw [(hNlaw g hg).2]
    have he : a*(crossoverCapLength g)^2*m g = a*m g*(crossoverCapLength g)^2 := by ring
    rw [he]
    exact hA
  have hQ₂ : Tendsto (fun g => (μ g).real (Q₂ g)) atTop (𝓝 0) := by
    have ht : Tendsto (fun g => ρ g/(δ/4)) atTop (𝓝 0) := by
      simpa only [zero_div] using hρ.div_const (δ/4)
    refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ ht
    filter_upwards [hBad,hρ₀,hm.eventually_gt_atTop 0] with g hB hr hp
    rw [hQB]
    exact real_tail_of_lintegral_le (μ g) (B g) hB.1 (m g) (ρ g) (δ/4) hp hr (by positivity) hB.2
  have hMeas (g : ℕ) : MeasurableSet (Q g) := by
    unfold Q
    split_ifs with hg
    · exact ((measurableSet_le measurable_const (((hZmeas g hg).div_const _).sub measurable_const).abs).union
        (measurableSet_le measurable_const (hNlaw g hg).1)).union
        (measurableSet_toMeasurable _ _)
    · exact MeasurableSet.univ
  have hQ : Tendsto (fun g => (μ g).real (Q g)) atTop (𝓝 0) := by
    have ht := (hQ₀.add hQ₁).add hQ₂
    simp only [zero_add] at ht
    refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ ht
    filter_upwards [hReady] with g hg
    rw [show Q g = Q₀ g ∪ Q₁ g ∪ Q₂ g by unfold Q; rw [ite_eq_left hg]]
    exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  refine ⟨fun g => (Q g)ᶜ,fun g => (hMeas g).compl,?_,?_⟩
  · have ht : Tendsto (fun g => 1-(μ g).real (Q g)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hQ
    apply ht.congr'
    filter_upwards [WP.Spectral.wpProbability_eventually_probability P G n
      ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)] with g hp
    let : IsProbabilityMeasure (μ g) := hp
    exact (probReal_compl_eq_one_sub (hMeas g)).symm
  · have hWaist : (0:ℝ) < 2*epsilon := by norm_num [epsilon]
    filter_upwards [hReady,hm.eventually_gt_atTop 0,crossover_cap_length_tendsto_zero.eventually_lt_const hWaist]
      with g hg hp hShort
    intro X hX
    have hQ' : X ∉ Q₀ g ∪ Q₁ g ∪ Q₂ g := by
      change X ∉ Q g at hX
      rw [show Q g = Q₀ g ∪ Q₁ g ∪ Q₂ g by unfold Q; rw [ite_eq_left hg]] at hX
      exact hX
    have hZ : (1-δ/4)*m g < Z g X := by
      apply (lt_div_iff₀ hp).mp
      have h := (abs_lt.mp (lt_of_not_ge (fun h => hQ' (.inl (.inl h))) :
          |Z g X/m g-1| < (δ/4:ℝ))).1
      linarith
    have hN' : (Fintype.card (NativeCrossoverNestedCandidates A hc T (β g) X):ℝ) < δ/4*m g := by
      have h : N g X < ENNReal.ofReal (δ/4*m g) := lt_of_not_ge (fun h => hQ' (.inl (.inr h)))
      have h' := (ENNReal.toReal_lt_toReal (show N g X ≠ ⊤ by simp [N]) ENNReal.ofReal_ne_top).mpr h
      rwa [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_natCast] at h'
    have hB' : ((nativeCrossoverFailures A hc T (β g) X (bad g X)).card:ℝ) < δ/4*m g := by
      have h : B g X < ENNReal.ofReal (δ/4*m g) := lt_of_not_ge
        (fun h => hQ' (.inr (subset_toMeasurable (μ g) _ h)))
      have h' := (ENNReal.toReal_lt_toReal (show B g X ≠ ⊤ by simp [B]) ENNReal.ofReal_ne_top).mpr h
      rwa [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_natCast] at h'
    have hKeep : Z g X ≤ ((nativeCrossoverGood A hc T (β g) X (bad g X)).card:ℝ) +
        ((nativeCrossoverFailures A hc T (β g) X (bad g X)).card:ℝ) +
        2*(Fintype.card (NativeCrossoverNestedCandidates A hc T (β g) X):ℝ) := by
      dsimp only [Z]
      exact_mod_cast native_crossover_good_card_lower A hc T (β g) X (bad g X) hg hShort
    nlinarith only [hZ,hN',hB',hKeep]

include Slices MI C₀ in
/-- The original WP mean lower-bounds the retained actual good caps with
probability tending to one. The only error input is the first moment of
the actual rejected list on these same samples. -/
theorem native_crossover_good_caps_fraction (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W₀ hs)
    (bad : ∀ g (X : M g), C g X → Prop) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hρ₀ : ∀ᶠ g in atTop, 0 ≤ ρ g)
    (hBad : ∀ᶠ g in atTop,
      let B (X : M g) := ((nativeCrossoverFailures A hc T (β g) X (bad g X)).card:ℝ≥0∞)
      let m := ∫ X : M g, (originalCrossoverCapCount H X:ℝ) ∂μ g
      Measurable B ∧ (∫⁻ X, B X ∂μ g) ≤ ENNReal.ofReal (ρ g*m)) :
    let m g := ∫ X : M g, (originalCrossoverCapCount H X:ℝ) ∂μ g
    ∃ E : ∀ g, Set (M g), (∀ g, MeasurableSet (E g)) ∧
      Tendsto (fun g => (μ g).real (E g)) atTop (𝓝 1) ∧
      ∀ᶠ g in atTop, ∀ X ∈ E g,
        m g/4 ≤ ((nativeCrossoverGood A hc T (β g) X (bad g X)).card:ℝ) :=
  native_crossover_good_caps_fraction_ae A hc T W₀ Slices MI C₀ n β
    hn c hcubic₀ hcubic hLabels bad (3/4) (by norm_num) ρ hρ hρ₀
    (hBad.mono fun _ hb => ⟨hb.1.aemeasurable,hb.2⟩) |>.imp fun _ h => by
      refine ⟨h.1,h.2.1,h.2.2.mono fun g hg X hX => ?_⟩
      exact (show _ = _ by ring).le.trans (hg X hX)

end WP.V5.DenseCapCount
