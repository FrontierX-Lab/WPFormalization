import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapScoreEvent
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSharpWindowErrors
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreNoEscape

/-! Removing the pruning length cutoff on bounded score windows of Appendix Q.5. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.PruningRetainedStarComparison
open scoped _root_.Topology ENNReal BigOperators

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {g n : ℕ}

/-- The finite count on the physical complete pruning family is the
sum of original WP type counts with both length restrictions enforced. -/
theorem shortCapScoreCount_eq_planarCount_sum (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (δ t : ℝ) :
    shortCapScoreCount (H := H) X δ t =
      ∑ j ∈ Finset.range (n - 1),
        H.planarCount X (j + 2) (min δ (capScoreRadius P g n (j + 2) t)) := by
  classical
  let F (j : ℕ) := H.shortPlanar X (j + 2) (min δ (capScoreRadius P g n (j + 2) t))
  have he : (pruningWaists X δ).filter (fun c =>
      capScore P g n (planarPrimitiveCuspType H c) (H.length c) ≤ t) =
      (Finset.range (n - 1)).biUnion F := by
    ext c
    rw [Finset.mem_filter, mem_pruningWaists, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hδ, S, hS⟩, hscore⟩
      have hmin := H.planar_stable c S hS
      have hmax : S.card ≤ n := by simpa using Finset.card_le_univ S
      let j := S.card - 2
      have hk : S.card = j + 2 := by dsimp only [j]; omega
      refine ⟨j, Finset.mem_range.mpr (by dsimp only [j]; omega),
        (H.mem_shortPlanar _ _ _ _).mpr ⟨le_min hδ ?_, S, hS, hk⟩⟩
      rw [planarPrimitiveCuspType_of_side H c S hS, hk] at hscore
      exact (capScore_le_iff_length_le P hg hn (by omega) t _).mp hscore
    · rintro ⟨j, _, hj⟩
      obtain ⟨hlen, S, hS, hk⟩ := (H.mem_shortPlanar _ _ _ _).mp hj
      refine ⟨⟨(le_min_iff.mp hlen).1, S, hS⟩, ?_⟩
      rw [planarPrimitiveCuspType_of_side H c S hS, hk]
      exact (capScore_le_iff_length_le P hg hn (by omega) t _).mpr (le_min_iff.mp hlen).2
  unfold shortCapScoreCount
  rw [he, Finset.card_biUnion]
  · simp only [F, H.planarCount_eq_card]
  · intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro c hj hk
    have heq := (H.planarLabels_card c (j + 2) _ hj).symm.trans
      (H.planarLabels_card c (k + 2) _ hk)
    exact hne (by omega)

theorem measurable_shortCapScoreCount (hg : 1 ≤ g) (hn : 2 ≤ n) (δ t : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => shortCapScoreCount (H := H) X δ t) := by
  simp_rw [shortCapScoreCount_eq_planarCount_sum hg hn]
  exact Finset.measurable_sum _ (fun j _ => H.measurable_planarCount g n (j + 2) _)

/-- Equality of the physical counts holds exactly when every cap in the
score prefix lies inside the original length cutoff. -/
theorem shortCapScoreCount_eq_full_iff (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (δ t : ℝ) :
    shortCapScoreCount (H := H) X δ t = capScoreCount H X t univ ↔
      ∀ (c : H.Primitive g n X) (S : Finset (Fin n)), H.planarSide c = some S →
        capScore P g n S.card (H.length c) ≤ t → H.length c ≤ δ := by
  classical
  rw [shortCapScoreCount_eq_planarCount_sum hg hn, capScoreCount]
  have indices : capScoreMarkIndices g n univ = Finset.range (n - 1) := by
    simp [capScoreMarkIndices]
  rw [indices]
  let radii (j : ℕ) := capScoreRadius P g n (j + 2) t
  let near (j : ℕ) := H.shortPlanar X (j + 2) (min δ (radii j))
  let all (j : ℕ) := H.shortPlanar X (j + 2) (radii j)
  have hsub (j : ℕ) : near j ⊆ all j := by
    intro c hc
    obtain ⟨hl, S, hS, hcard⟩ := (H.mem_shortPlanar _ _ _ _).mp hc
    exact (H.mem_shortPlanar _ _ _ _).mpr ⟨(le_min_iff.mp hl).2, S, hS, hcard⟩
  simp only [H.planarCount_eq_card]
  change (∑ j ∈ Finset.range (n - 1), (near j).card) =
    (∑ j ∈ Finset.range (n - 1), (all j).card) ↔ _
  constructor
  · intro heq c S hS hscore
    have hmin := H.planar_stable c S hS
    have hmax : S.card ≤ n := by simpa using Finset.card_le_univ S
    let j := S.card - 2
    have hk : S.card = j + 2 := by dsimp [j]; omega
    have hj : j ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by dsimp [j]; omega)
    have hlen : H.length c ≤ radii j := by
      dsimp only [radii]
      rw [← hk]
      exact (capScore_le_iff_length_le P hg hn hmin t _).mp hscore
    have hall : c ∈ all j := (H.mem_shortPlanar _ _ _ _).mpr ⟨hlen, S, hS, hk⟩
    by_contra hlong
    have hnot : c ∉ near j := fun hc => hlong
      (le_min_iff.mp ((H.mem_shortPlanar _ _ _ _).mp hc).1).1
    have hlt : (near j).card < (all j).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub j, fun h => hnot (h.symm ▸ hall)⟩)
    exact (ne_of_lt (Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hsub i)) ⟨j, hj, hlt⟩)) heq
  · intro hlong
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.Subset.antisymm (hsub j)
    intro c hc
    obtain ⟨hlen, S, hS, hcard⟩ := (H.mem_shortPlanar _ _ _ _).mp hc
    have hs : capScore P g n S.card (H.length c) ≤ t := by
      rw [hcard]
      exact (capScore_le_iff_length_le P hg hn (by omega) t _).mpr hlen
    exact (H.mem_shortPlanar _ _ _ _).mpr ⟨le_min (hlong c S hS hs) hlen, S, hS, hcard⟩

section WP

variable (T : MulticurveTopology.{u, v, w, z} G H)

/-- Uniformly on a fixed bounded score prefix, every original cap lies
inside the pruning cutoff with WP probability tending to one. -/
theorem pruning_length_contains_bounded_cap_score_of_scale_limits
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hscale : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) /
      (denseEpsilon g (n g) * denseS P g (n g))) atTop (𝓝 0))
    (hsub : Tendsto (fun g : ℕ => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) (W : ℝ) (hW : 0 ≤ W) :
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g, ∀ t ≤ W,
        shortCapScoreCount (H := H) X (qPruningLength (n g)) t =
          capScoreCount H X t univ := by
  let Bad (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    if 1 ≤ g ∧ 2 ≤ n g then
      {X | shortCapScoreCount (H := H) X (qPruningLength (n g)) W ≠ capScoreCount H X W univ}
    else ∅
  have hstable : ∀ᶠ g in atTop, 2 ≤ g ∧ 2 ≤ n g :=
    (eventually_ge_atTop _).and ((dense_cusps_tendsto n hn).eventually_ge_atTop 2)
  have hmeas (g : ℕ) : MeasurableSet (Bad g) := by
    by_cases h : 1 ≤ g ∧ 2 ≤ n g
    · have he : Bad g = {X | shortCapScoreCount (H := H) X (qPruningLength (n g)) W =
          capScoreCount H X W univ}ᶜ := by ext X; simp [Bad, h]
      rw [he]
      exact (measurableSet_eq_fun (measurable_shortCapScoreCount (H := H) h.1 h.2
        (qPruningLength (n g)) W) (capScoreCount_measurable H g (n g) W univ)).compl
    · simp [Bad, h]
  refine ⟨Bad, hmeas, ?_, ?_⟩
  · apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le zero_le, ?_⟩
    intro a ha
    obtain ⟨η, hη, hηa⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < a := by
      by_cases ha' : a = ⊤
      · exact ⟨1, zero_lt_one, ha' ▸ ENNReal.ofReal_lt_top⟩
      · have h := ENNReal.toReal_pos ha.ne' ha'
        refine ⟨a.toReal / 2, half_pos h, ?_⟩
        calc
          _ < ENNReal.ofReal a.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff h).mpr (half_lt_self h)
          _ = a := ENNReal.ofReal_toReal ha'
    obtain ⟨m, M, hm, hmM, hcompact⟩ := subcubic_capScoreCount_compact_mark_restriction
      H T MI n hn hsub W η hW hη
    have hlength := capScore_bounded_mark_length_le_of_log_scale P n hn hscale W M hW (hm.le.trans hmM)
    filter_upwards [hstable, hcompact, hlength] with g hg hcompact hlen
    have hst : 1 ≤ g ∧ 2 ≤ n g := ⟨by omega, hg.2⟩
    have hsub : Bad g ⊆ {X | 0 < capScoreCount H X W (Icc m M)ᶜ} := by
      intro X hX
      change 0 < capScoreCount H X W (Icc m M)ᶜ
      by_contra hs
      apply (show shortCapScoreCount (H := H) X (qPruningLength (n g)) W ≠
          capScoreCount H X W univ by simpa only [Bad, ite_eq_left hst, mem_ofPred_eq] using hX)
      apply (shortCapScoreCount_eq_full_iff hst.1 hst.2 X (qPruningLength (n g)) W).mpr
      intro c S hS hscore
      have hmark : capMark g (n g) S.card ≤ M := by
        by_contra h
        exact hs ((capScoreCount_pos_iff H hst.1 hst.2 X W (Icc m M)ᶜ).mpr
          ⟨c, S, hS, hscore, fun hmem => h hmem.2⟩)
      exact hlen S.card (H.planar_stable c S hS) W ⟨hW, le_rfl⟩ _ hscore hmark
    exact ((measure_mono hsub).trans hcompact.2.1).trans_lt hηa
  · filter_upwards [hstable] with g hg
    have hst : 1 ≤ g ∧ 2 ≤ n g := ⟨by omega, hg.2⟩
    intro X hX t ht
    have he : shortCapScoreCount (H := H) X (qPruningLength (n g)) W =
        capScoreCount H X W univ := by
      simpa only [Bad, ite_eq_left hst, mem_ofPred_eq, not_not] using hX
    have hl := (shortCapScoreCount_eq_full_iff hst.1 hst.2 X (qPruningLength (n g)) W).mp he
    exact (shortCapScoreCount_eq_full_iff hst.1 hst.2 _ _ t).mpr
      (fun c S hS hscore => hl c S hS (hscore.trans ht))

/-- Uniformly on a fixed bounded score prefix, every original cap lies
inside the pruning cutoff with WP probability tending to one. -/
theorem pruning_length_contains_bounded_cap_score_with_high_probability
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hw : PersistenceWindow P n) (W : ℝ) (hW : 0 ≤ W) :
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g, ∀ t ≤ W,
        shortCapScoreCount (H := H) X (qPruningLength (n g)) t =
          capScoreCount H X t univ :=
  pruning_length_contains_bounded_cap_score_of_scale_limits T MI n hn
    (persistence_log_div_epsilonS_tendsto_zero P n hn hw) (persistence_subcubic P n hn hw) W hW

end WP

end WP.V5.Stage1.PruningCapScoreComparison
