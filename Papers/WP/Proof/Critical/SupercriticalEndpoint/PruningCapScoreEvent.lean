import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapScoreComparison

/-! A same-surface WP transfer from the original short planar scores to
the complete positive spectral counts in a bounded rescaled window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.Stage1.PruningCapScoreComparison

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseScales WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.Spectral.RelativeGeodesic
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.PruningRetainedArea
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.PruningWPComparison
open WP.V5.Stage1.PruningRetainedStarComparison WP.V5.Stage1.PruningRetainedStarLower
open WP.V5.Stage1.PruningAttachment WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.NativeRetainedStar

section AreaEvent

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)

private def capFractionBad (n : ℕ → ℕ) (θ : ℝ) (g : ℕ) :
    Set (G.Moduli g (n g) (fun _ => 0)) :=
  let L := Real.log ((n g : ℝ) + 2)
  {X | θ * (Real.pi * (n g : ℝ)) ≤
    shortEligibleCapArea H X (L ^ 2 / denseS P g (n g)) L⁻¹}

/-- The Q.6 cap area bound gives decay at every fixed positive fraction of
the deterministic trimmed-area lower bound. -/
private theorem capFractionBad_tendsto_zero (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hlimit : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 4 / (g : ℝ)) atTop (𝓝 0))
    (θ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun g => wpProbability G g (n g) (capFractionBad (H := H) n θ g))
      atTop (𝓝 0) := by
  obtain ⟨D, hD, hmean⟩ := dense_short_eligible_cap_area_mean_le H T MI
  have hz := hlimit.const_mul (D / (θ * Real.pi))
  rw [mul_zero] at hz
  have hr : Tendsto (fun g =>
      (wpProbability G g (n g)).real (capFractionBad (H := H) n θ g)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_ hz
    have he := (actual_epsilon_cusp_genus_ratio n hn).eventually
      (eventually_gt_nhds (show (1 : ℝ) < 5 / 2 by norm_num))
    filter_upwards [hmean n hn, he, eventually_ge_atTop (2 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hm he hg hn'
    let L := Real.log ((n g : ℝ) + 2)
    let τ := L ^ 2 / denseS P g (n g)
    let ε := denseEpsilon g (n g)
    let a := θ * (Real.pi * (n g : ℝ))
    have hn₀ : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
    have hg₀ : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    have he₀ := (dense_parameters_positive P g (n g) (by omega) hn').2.1
    have ha : 0 < a := by dsimp [a]; positivity
    have he' : (g : ℝ) ≤ ε * (n g : ℝ) := by
      have h := (lt_div_iff₀ hg₀).mp he
      simpa only [one_mul] using h.le
    have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := wpProbability G g (n g))
      (f := fun X => shortEligibleCapArea H X τ L⁻¹)
      (ae_of_all _ (fun X => shortEligibleCapArea_nonneg H X τ L⁻¹))
      (shortEligibleCapArea_integrable H T MI hg τ L⁻¹) a
    calc
      _ ≤ (D * (L ^ 2) ^ 2 / ε) / a := by
        apply (le_div_iff₀ ha).mpr
        simpa only [capFractionBad, measureReal_def, mul_comm] using hMarkov.trans hm
      _ = D / (θ * Real.pi) * (L ^ 4 / (ε * (n g : ℝ))) := by
        dsimp only [a]
        field_simp [he₀.ne', hn₀.ne', hθ.ne', Real.pi_ne_zero]
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hg₀ he') (by positivity)
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  rw [ENNReal.ofReal_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro g
  let := wpProbability_isFinite G g (n g)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end AreaEvent

/-- The harmonic trial direction of Q.14 gives the lower positive spectrum
count on one original WP event. This direction uses the physical collar and
Q.6 star estimates without a Neumann gap on the pruned pieces. -/
theorem pruning_spectrum_lower_by_short_cap_scores_without_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (W : ℝ) (hW : 0 ≤ W) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 1) :
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g,
        ∀ l : SL2Lift (sourceDeck (A.model g (n g) X).surface),
          let M := A.model g (n g) X
          letI : DiscreteTopology l.group := source_lift_discrete M.surface l
          letI : IsCancelSMul l.group ℍ := source_lift_free M.surface l
          ∀ (hG : PartialSpectral.GraphSingleValued
              (ActualOperator.closedDifferentialGraph l.group)),
            ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)) →
            ∀ t ∈ Icc 0 W,
              let Λ := t / (physicalP * denseS P g (n g))
              let N := ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ}
              let δ := qPruningLength (n g)
              (shortCapScoreCount (H := H) X δ ((1 - ζ) * t) : ℝ≥0∞) ≤ N := by
  classical
  let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
  let b (g : ℕ) := (Real.sqrt (L g))⁻¹
  let δ (g : ℕ) := qPruningLength (n g)
  let S (g : ℕ) := denseS P g (n g)
  let τ (g : ℕ) := L g ^ 2 / S g
  let θ := ζ / 4
  have hθ : 0 < θ := by dsimp [θ]; exact div_pos hζ.1 (by norm_num)
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hN := (dense_cusps_tendsto n hn)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hN))
  have hb : Tendsto b atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop
  have hDist : Tendsto (fun g => (1 + 4 * b g) / (1 - 3 * b g / Real.pi)) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun g => 1 + 4 * b g) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using (hb.const_mul 4).const_add 1
    have h₂ : Tendsto (fun g => 1 - 3 * b g / Real.pi) atTop (𝓝 1) := by
      simpa only [mul_zero, zero_div, sub_zero] using
        ((hb.const_mul 3).div_const Real.pi).const_sub 1
    have h := h₁.div h₂ one_ne_zero
    change Tendsto (fun g => (1 + 4 * b g) / (1 - 3 * b g / Real.pi)) atTop (𝓝 (1 / 1)) at h
    simpa only [div_one] using h
  obtain ⟨Bad, hBad, hBadlim, hBase⟩ :=
    pruning_retained_budget_high_probability A T AC Cuts C MI RG n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ
  let E := capFractionBad (H := H) n θ
  have hE (g : ℕ) : MeasurableSet (E g) :=
    measurableSet_le measurable_const (shortEligibleCapArea_measurable H _ _)
  have hgenus := (q14_auxiliary_limits_of_sharp_error_scale P n hn
    (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)).2
  have hsubquarter := persistence_window_subquarter P n hn hw (W / physicalP) (div_nonneg hW hP.le)
  have hElim := capFractionBad_tendsto_zero T MI n hn hgenus θ hθ
  refine ⟨fun g => Bad g ∪ E g, fun g => (hBad g).union (hE g), ?_, ?_⟩
  · have hsum := hBadlim.add hElim
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun _ => measure_union_le _ _)
  have hLg : ∀ᶠ g in atTop, max 1 (W / physicalP) ≤ L g := hL.eventually_ge_atTop _
  have hdist := hDist.eventually_lt_const (show (1 : ℝ) < 1 + θ by linarith)
  have hbpi := hb.eventually_lt_const (show 0 < Real.pi / 3 by positivity)
  filter_upwards [hBase, hdist, hLg, hbpi, eventually_pruning_trim_bounds n hn,
    eventually_ge_atTop (2 : ℕ), hN.eventually_ge_atTop 2, hsubquarter] with
    g hBaseg hdistg hLg hbpi htrim hg hn' hΛ₄
  intro X hX l
  dsimp only
  let M := A.model g (n g) X
  let _ : DiscreteTopology l.group := source_lift_discrete M.surface l
  let _ : IsCancelSMul l.group ℍ := source_lift_free M.surface l
  intro hG hnoncompact t ht
  let Λ := t / (physicalP * S g)
  have hS : 0 < S g := (dense_parameters_positive P g (n g) (by omega) hn').2.2.2.2
  have hPS : 0 < physicalP * S g := mul_pos hP hS
  have hΛ : Λ ∈ Icc 0 ((W / physicalP) / S g) := by
    refine ⟨div_nonneg ht.1 hPS.le, ?_⟩
    rw [div_div]
    exact div_le_div_of_nonneg_right ht.2 hPS.le
  have hL₁ : 1 ≤ L g := (le_max_left _ _).trans hLg
  have hL₀ : 0 < L g := zero_lt_one.trans_le hL₁
  have hLτ : Λ ≤ τ g := hΛ.2.trans
    (div_le_div_of_nonneg_right ((le_max_right _ _).trans (hLg.trans
      (by nlinarith only [hL₁, mul_nonneg hL₀.le (sub_nonneg.mpr hL₁)]))) hS.le)
  obtain ⟨k, f, o, ho, root, U, hfamily, _, _, _, hsides, _, hNative⟩ :=
    hBaseg X (fun h => hX (Or.inl h))
  let F := cutClasses M.surface (AC.complete_domain g (n g) X) M.curves l (physicalCut A X f)
  let K := actualTrimmedAmbient l.group F (b g)
  obtain ⟨p, hp, hY, hnest, _, hhalf, _, _, _⟩ := hNative l
  obtain ⟨hb₀, hsmall, _, hδ, _⟩ := htrim
  have hside := fun i => (hsides i).1
  have hgen := fun i => (hsides i).2.1
  have hlabel := fun i => (hsides i).2.2.2
  have hlen (e : Fin k) : H.length (f e) ≤ δ g := by
    have h := (hfamily (f e)).mpr (mem_range_self e)
    exact (mem_pruningWaists.mp h).1
  have hA := actual_trimmed_area_cusp_lower T A AC o X f ho l (by omega)
    (b g) (δ g) hb₀ hsmall hbpi.le hδ hlen
  have hn₀ : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  have hA₀ : 0 < (OrbitSurface.area l.group K).toReal := (mul_pos Real.pi_pos hn₀).trans_le hA
  let μ := selectedNativeCapFraction A T AC o X f l p U (b g) (τ g)
  have hfull := actual_retained_full_area_le T A AC Cuts o X f ho l p hp hY U K
    (b g) (τ g) (δ g) hδ hlen hside hgen hlabel
  have hmass : selectedNativeCapMass A T AC o X f l p U K (b g) (τ g) ≤
      shortEligibleCapArea H X (τ g) (δ g) := by
    apply le_trans _ hfull
    unfold selectedNativeCapMass
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨harea, hmask⟩ := SourceBranchArea.original_native_planar_branch_area A T AC Cuts o X f ho l
      p hp hY i (U i) (hside i) (hgen i)
    unfold nativeSideMass
    simp only [preimage_univ]
    rw [harea]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmask K)
  have hμ : μ < θ := by
    apply (div_lt_iff₀ hA₀).mpr
    have he : shortEligibleCapArea H X (τ g) (δ g) < θ * (Real.pi * (n g : ℝ)) :=
      lt_of_not_ge (fun h => hX (Or.inr h))
    exact (hmass.trans_lt he).trans_le (mul_le_mul_of_nonneg_left hA hθ.le)
  have hμ₁ : μ < 1 := hμ.trans (by dsimp [θ]; linarith [hζ.2])
  let α := (1 + 4 * δ g / b g) / (1 - 3 * b g / Real.pi)
  have hδb : δ g / b g = b g := by
    change (L g)⁻¹ / (Real.sqrt (L g))⁻¹ = (Real.sqrt (L g))⁻¹
    have hs := Real.sqrt_pos.mpr hL₀
    field_simp [hL₀.ne', hs.ne']
    exact Real.sq_sqrt hL₀.le
  have hα : α < 1 + θ := by
    dsimp only [α]
    rw [show 4 * δ g / b g = 4 * b g by rw [mul_div_assoc, hδb]]
    exact hdistg
  have hbδ : 0 ≤ δ g := inv_nonneg.mpr hL₀.le
  have hα₀ : 0 < α := by
    have h₁ : 0 ≤ 4 * δ g / b g := div_nonneg (mul_nonneg (by norm_num) hbδ) hb₀
    have h₂ : 3 * b g / Real.pi < 1 :=
      (div_lt_one Real.pi_pos).mpr (by linarith)
    exact div_pos (by linarith only [h₁]) (sub_pos.mpr h₂)
  have hbpos : 0 < b g := inv_pos.mpr (Real.sqrt_pos.mpr hL₀)
  have hlenb (i : Fin k) : H.length (f i) < b g :=
    (hlen i).trans_lt (hδ.trans_lt (by linarith))
  have hm₀ : 0 < nativeRetainedRootMass A T AC o X f l p U (b g) (τ g) :=
    (div_pos hA₀ (by norm_num)).trans_le hhalf
  have hSpectrum := retained_star_count_le_original_spectrum A T AC Cuts o X f ho l
    p hp hY U (b g) (τ g) root hb₀ hsmall hlenb hside
    (fun i => (hsides i).2.2.1) hnest hm₀ hG hnoncompact Λ hΛ.1 (hΛ.2.trans_lt hΛ₄)
  have hStar := original_short_cap_score_count_le_retained_star A T AC Cuts o X f ho l
    p hp hY U hside hgen hlabel (b g) (δ g) (τ g) Λ hb₀ hbδ
    hbpi hδ hsmall hfamily hlen hS hg hΛ.1 hLτ hμ₁
  dsimp only at hStar
  rw [show physicalP * S g * Λ = t by
    dsimp only [Λ]
    field_simp [hPS.ne', hP.ne', hS.ne']] at hStar
  have hlower : (1 - ζ) * t ≤ (1 - μ) * t / α := by
    apply (le_div_iff₀ hα₀).mpr
    have hcomp : (1 - ζ) * α ≤ 1 - μ := by
      have h := mul_le_mul_of_nonneg_left hα.le (sub_nonneg.mpr hζ.2.le)
      dsimp only [θ] at hμ h
      nlinarith only [h, hμ, hζ.1, sq_nonneg ζ]
    simpa only [mul_right_comm (1 - ζ) t α] using mul_le_mul_of_nonneg_right hcomp ht.1
  have mono : Monotone (shortCapScoreCount (H := H) X (δ g)) := by
    intro x y hxy
    apply Finset.card_le_card
    intro e he
    obtain ⟨he, hscore⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he, hscore.trans hxy⟩
  apply le_trans _ hSpectrum
  exact_mod_cast (mono hlower).trans hStar

/-- On one original WP event the inclusive spectral counts on every
bounded rescaled window lie between the two dilated physical short
cap-score counts under the 17/2 condition. The use of M.1 is solely through the Q.5 gaps. -/
theorem pruning_spectrum_short_cap_score_window_from_m1_of_sharp_error_scale
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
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
    (hcδ : 2 * Real.pi * c < 1) (W : ℝ) (hW : 0 ≤ W) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 1) :
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g,
        ∀ l : SL2Lift (sourceDeck (A.model g (n g) X).surface),
          let M := A.model g (n g) X
          letI : DiscreteTopology l.group := source_lift_discrete M.surface l
          letI : IsCancelSMul l.group ℍ := source_lift_free M.surface l
          ∀ (hG : PartialSpectral.GraphSingleValued
              (ActualOperator.closedDifferentialGraph l.group)),
            ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)) →
            ∀ t ∈ Icc 0 W,
              let Λ := t / (physicalP * denseS P g (n g))
              let N := ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ}
              let δ := qPruningLength (n g)
              (shortCapScoreCount (H := H) X δ ((1 - ζ) * t) : ℝ≥0∞) ≤ N ∧
              N ≤ (shortCapScoreCount (H := H) X δ ((1 + ζ) * t) : ℝ≥0∞) := by
  classical
  let L (g : ℕ) := Real.log ((n g : ℝ) + 2)
  let b (g : ℕ) := (Real.sqrt (L g))⁻¹
  let δ (g : ℕ) := qPruningLength (n g)
  let S (g : ℕ) := denseS P g (n g)
  let τ (g : ℕ) := L g ^ 2 / S g
  let θ := ζ / 4
  have hθ : 0 < θ := by dsimp [θ]; exact div_pos hζ.1 (by norm_num)
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hN := (dense_cusps_tendsto n hn)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hN))
  have hb : Tendsto b atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop
  have hDist : Tendsto (fun g => (1 + 4 * b g) / (1 - 3 * b g / Real.pi)) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun g => 1 + 4 * b g) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using (hb.const_mul 4).const_add 1
    have h₂ : Tendsto (fun g => 1 - 3 * b g / Real.pi) atTop (𝓝 1) := by
      simpa only [mul_zero, zero_div, sub_zero] using
        ((hb.const_mul 3).div_const Real.pi).const_sub 1
    have h := h₁.div h₂ one_ne_zero
    change Tendsto (fun g => (1 + 4 * b g) / (1 - 3 * b g / Real.pi)) atTop (𝓝 (1 / 1)) at h
    simpa only [div_one] using h
  obtain ⟨Bad, hBad, hBadlim, hBase⟩ :=
    pruning_retained_star_window_convergence_from_m1_of_sharp_error_scale A T AC Cuts C MI RG hm1 n hn hw
      C₀ C₁ c hC₀ hC₁ hc hcδ (W / physicalP) (div_nonneg hW hP.le) hθ
  let E := capFractionBad (H := H) n θ
  have hE (g : ℕ) : MeasurableSet (E g) :=
    measurableSet_le measurable_const (shortEligibleCapArea_measurable H _ _)
  have hgenus := (q14_auxiliary_limits_of_sharp_error_scale P n hn hw).2
  have hElim := capFractionBad_tendsto_zero T MI n hn hgenus θ hθ
  refine ⟨fun g => Bad g ∪ E g, fun g => (hBad g).union (hE g), ?_, ?_⟩
  · have hsum := hBadlim.add hElim
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun _ => measure_union_le _ _)
  have hLg : ∀ᶠ g in atTop, max 1 (W / physicalP) ≤ L g := hL.eventually_ge_atTop _
  have hdist := hDist.eventually_lt_const (show (1 : ℝ) < 1 + θ by linarith)
  have hbpi := hb.eventually_lt_const (show 0 < Real.pi / 3 by positivity)
  filter_upwards [hBase, hdist, hLg, hbpi, eventually_pruning_trim_bounds n hn,
    eventually_ge_atTop (2 : ℕ), hN.eventually_ge_atTop 2] with g hBaseg hdistg hLg hbpi htrim hg hn'
  intro X hX l
  dsimp only
  let M := A.model g (n g) X
  let _ : DiscreteTopology l.group := source_lift_discrete M.surface l
  let _ : IsCancelSMul l.group ℍ := source_lift_free M.surface l
  intro hG hnoncompact t ht
  let Λ := t / (physicalP * S g)
  have hS : 0 < S g := (dense_parameters_positive P g (n g) (by omega) hn').2.2.2.2
  have hPS : 0 < physicalP * S g := mul_pos hP hS
  have hΛ : Λ ∈ Icc 0 ((W / physicalP) / S g) := by
    refine ⟨div_nonneg ht.1 hPS.le, ?_⟩
    rw [div_div]
    exact div_le_div_of_nonneg_right ht.2 hPS.le
  have hL₁ : 1 ≤ L g := (le_max_left _ _).trans hLg
  have hL₀ : 0 < L g := zero_lt_one.trans_le hL₁
  have hLτ : Λ ≤ τ g := hΛ.2.trans
    (div_le_div_of_nonneg_right ((le_max_right _ _).trans (hLg.trans
      (by nlinarith only [hL₁, mul_nonneg hL₀.le (sub_nonneg.mpr hL₁)]))) hS.le)
  obtain ⟨k, f, o, ho, _, U, hfamily, _, _, _, hsides, _, hNative⟩ :=
    hBaseg.2 X (fun h => hX (Or.inl h))
  let F := cutClasses M.surface (AC.complete_domain g (n g) X) M.curves l (physicalCut A X f)
  let K := actualTrimmedAmbient l.group F (b g)
  obtain ⟨p, hp, hY, _, _, _, _, _, _, _, herr, hCount⟩ := hNative l
  obtain ⟨hb₀, hsmall, _, hδ, _⟩ := htrim
  have hside := fun i => (hsides i).1
  have hgen := fun i => (hsides i).2.1
  have hlabel := fun i => (hsides i).2.2.2
  have hlen (e : Fin k) : H.length (f e) ≤ δ g := by
    have h := (hfamily (f e)).mpr (mem_range_self e)
    exact (mem_pruningWaists.mp h).1
  have hA := actual_trimmed_area_cusp_lower T A AC o X f ho l (by omega)
    (b g) (δ g) hb₀ hsmall hbpi.le hδ hlen
  have hn₀ : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  have hA₀ : 0 < (OrbitSurface.area l.group K).toReal := (mul_pos Real.pi_pos hn₀).trans_le hA
  let μ := selectedNativeCapFraction A T AC o X f l p U (b g) (τ g)
  have hfull := actual_retained_full_area_le T A AC Cuts o X f ho l p hp hY U K
    (b g) (τ g) (δ g) hδ hlen hside hgen hlabel
  have hmass : selectedNativeCapMass A T AC o X f l p U K (b g) (τ g) ≤
      shortEligibleCapArea H X (τ g) (δ g) := by
    apply le_trans _ hfull
    unfold selectedNativeCapMass
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨harea, hmask⟩ := SourceBranchArea.original_native_planar_branch_area A T AC Cuts o X f ho l
      p hp hY i (U i) (hside i) (hgen i)
    unfold nativeSideMass
    simp only [preimage_univ]
    rw [harea]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmask K)
  have hμ : μ < θ := by
    apply (div_lt_iff₀ hA₀).mpr
    have he : shortEligibleCapArea H X (τ g) (δ g) < θ * (Real.pi * (n g : ℝ)) :=
      lt_of_not_ge (fun h => hX (Or.inr h))
    exact (hmass.trans_lt he).trans_le (mul_le_mul_of_nonneg_left hA hθ.le)
  have hμ₁ : μ < 1 := hμ.trans (by dsimp [θ]; linarith [hζ.2])
  let α := (1 + 4 * δ g / b g) / (1 - 3 * b g / Real.pi)
  have hδb : δ g / b g = b g := by
    change (L g)⁻¹ / (Real.sqrt (L g))⁻¹ = (Real.sqrt (L g))⁻¹
    have hs := Real.sqrt_pos.mpr hL₀
    field_simp [hL₀.ne', hs.ne']
    exact Real.sq_sqrt hL₀.le
  have hα : α < 1 + θ := by
    dsimp only [α]
    rw [show 4 * δ g / b g = 4 * b g by rw [mul_div_assoc, hδb]]
    exact hdistg
  have hbδ : 0 ≤ δ g := inv_nonneg.mpr hL₀.le
  have hα₀ : 0 < α := by
    have h₁ : 0 ≤ 4 * δ g / b g := div_nonneg (mul_nonneg (by norm_num) hbδ) hb₀
    have h₂ : 3 * b g / Real.pi < 1 :=
      (div_lt_one Real.pi_pos).mpr (by linarith)
    exact div_pos (by linarith only [h₁]) (sub_pos.mpr h₂)
  let retained := retainedSourceEdges A T AC o X f l p U K (b g) (τ g)
  let norm := originalAttachmentGramNorm (T.cut o) U retained (componentIndex (T.cut o) U retained)
    (fun i => (WP.V5.Stage1.ActualCoreMean.nativeMaskedMeasure A T AC o X f l p (b g) i).real univ)
    (fun i => conductance (H.length (f i)) (physicalTrimmingRadius (H.length (f i)) (b g)))
  let γ := (c ^ 2 / (144 * C₁ ^ 2)) * (denseEpsilon g (n g) ^ 2 / L g ^ 4)
  let cap := qWaistCutoff g (n g) C₁
  let r := pruningComparisonEnergy (δ g) (b g) γ (τ g) cap norm /
    pruningComparisonMass Λ (b g) γ (C₀ * L g) (τ g) cap
  obtain ⟨_, hratio⟩ := herr Λ hΛ
  change |r - 1| < θ at hratio
  have hr : 0 ≤ r := by
    have h := (abs_lt.mp hratio).1
    dsimp only [θ] at h
    linarith only [h, hζ.2]
  have hCount' := hCount hG hnoncompact Λ hΛ
  have Hcount := original_count_sandwich_by_short_cap_scores A T AC Cuts o X f ho l
    p hp hY U hside hgen hlabel (b g) (δ g) (τ g) Λ r hb₀ (inv_nonneg.mpr hL₀.le)
    hbpi hδ hsmall hfamily hlen hS hg hΛ.1 hLτ hr hG hμ₁ (by
      rw [show r * Λ = pruningComparisonEnergy (δ g) (b g) γ (τ g) cap norm * Λ /
        pruningComparisonMass Λ (b g) γ (C₀ * L g) (τ g) cap from div_mul_eq_mul_div _ _ _]
      exact hCount')
  dsimp only at Hcount
  rw [show physicalP * S g * Λ = t by
    dsimp only [Λ]
    field_simp [hPS.ne', hP.ne', hS.ne']] at Hcount
  have hlower : (1 - ζ) * t ≤ (1 - μ) * t / α := by
    apply (le_div_iff₀ hα₀).mpr
    have hcomp : (1 - ζ) * α ≤ 1 - μ := by
      have h := mul_le_mul_of_nonneg_left hα.le (sub_nonneg.mpr hζ.2.le)
      dsimp only [θ] at hμ h
      nlinarith only [h, hμ, hζ.1, sq_nonneg ζ]
    simpa only [mul_right_comm (1 - ζ) t α] using mul_le_mul_of_nonneg_right hcomp ht.1
  have hupper : r * t ≤ (1 + ζ) * t := by
    have h := (abs_lt.mp hratio).2
    dsimp only [θ] at h
    exact mul_le_mul_of_nonneg_right (by linarith only [h, hζ.1]) ht.1
  have mono : Monotone (shortCapScoreCount (H := H) X (δ g)) := by
    intro x y hxy
    apply Finset.card_le_card
    intro e he
    obtain ⟨he, hscore⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he, hscore.trans hxy⟩
  constructor
  · apply le_trans _ Hcount.1
    exact_mod_cast mono hlower
  · apply Hcount.2.trans
    exact_mod_cast mono hupper

/-- On one original WP event the inclusive spectral counts on every
bounded rescaled window lie between the two dilated physical short
cap-score counts. The use of M.1 is solely through the Q.5 gaps. -/
theorem pruning_spectrum_short_cap_score_window_from_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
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
    (hcδ : 2 * Real.pi * c < 1) (W : ℝ) (hW : 0 ≤ W) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 1) : type_of% (
      pruning_spectrum_short_cap_score_window_from_m1_of_sharp_error_scale A T AC Cuts C MI RG hm1 n hn
        (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)
        C₀ C₁ c hC₀ hC₁ hc hcδ W hW hζ
  ) :=
  pruning_spectrum_short_cap_score_window_from_m1_of_sharp_error_scale A T AC Cuts C MI RG hm1 n hn
    (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)
    C₀ C₁ c hC₀ hC₁ hc hcδ W hW hζ

end WP.V5.Stage1.PruningCapScoreComparison
