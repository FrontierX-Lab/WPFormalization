import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreNoEscape
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PrunedCutExclusion
import Papers.WP.Proof.Critical.SupercriticalEndpoint.Exclusion
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEpsilonScale

/-! The common-boundary cut test in the Cheeger part of Appendix Q. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointWaists

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.DenseScales
open WP.V5.EndpointCuts WP.V5.CommonBoundary WP.V5.CompetingCuts
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortActualCutRealizationGeometry
open scoped BigOperators ENNReal Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)

/-- The physical ratio test on all original common-boundary cuts, including
single planar waists. Both areas are the actual component-region areas. -/
def physicalCommonBoundaryRatioEvent (g n : ℕ) (u : ℝ) :
    Set (G.Moduli g n (fun _ => 0)) :=
  {X | ∃ r : ℕ, 0 < r ∧ ∃ f : Fin r → H.Primitive g n X,
    Function.Injective f ∧
    (∀ e, SimpleTrace (A.model g n X) (A.primitiveEquiv g n X (f e))) ∧
    (∀ e j, e ≠ j → Disjoint
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f e)))
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f j)))) ∧
    PhysicalCommonBoundary A f ∧
    ∀ K : ConnectedComponents (cutComplement A f),
      (∑ e, H.length (f e)) ≤ u *
        ((A.model g n X).surface.area (physicalComponentRegion A f K)).toReal}

include AC Cuts in
private theorem physical_ratio_event_waist_score {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ)
    (hcut : X ∈ physicalCommonBoundaryRatioEvent A g n (t / (2 * Real.pi * denseS P g n)))
    (hcomp : X ∉ physicalCommonBoundaryCompetingEvent A g n
      (t / (2 * Real.pi * denseS P g n))) :
    0 < capScoreCount H X t univ := by
  let u := t / (2 * Real.pi * denseS P g n)
  obtain ⟨r, hr, f, hfinj, hsimple, hdisj, hphysical, harea⟩ := hcut
  have hplanar : ¬ (r = 1 → ∀ e, H.planarSide (f e) = none) := fun h =>
    hcomp ⟨r, hr, f, hfinj, hsimple, hdisj, hphysical, h, harea⟩
  push Not at hplanar
  obtain ⟨rfl, e, he⟩ := hplanar
  have he0 : e = 0 := Subsingleton.elim _ _
  subst e
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.mp he
  obtain ⟨K, hK⟩ := planar_component_area A T AC Cuts hg f
    ((AC.simple_iff g n X (f 0)).mpr (hsimple 0)) hphysical S hS
  have hlength := harea K
  rw [hK, Fin.sum_univ_one] at hlength
  have hSpos := (dense_parameters_positive P g n hg hn).2.2.2.2
  have hnorm : u * (2 * Real.pi * ((S.card : ℝ) - 1)) =
      capScoreRadius P g n S.card t := by
    unfold u capScoreRadius
    field_simp [Real.pi_ne_zero, hSpos.ne']
  have hscore : capScore P g n S.card (H.length (f 0)) ≤ t :=
    (capScore_le_iff_length_le P hg hn (H.planar_stable _ _ hS) t _).mpr
      (hlength.trans_eq hnorm)
  exact (capScoreCount_pos_iff H hg hn X t univ).mpr
    ⟨f 0, S, hS, hscore, mem_univ _⟩

include AC Cuts in
theorem physical_ratio_event_of_planar_waist
    {g n : ℕ} (hg : 1 ≤ g) {X : G.Moduli g n (fun _ => 0)}
    (γ : H.Primitive g n X) (S : Finset (Fin n)) (hS : H.planarSide γ = some S)
    (u : ℝ) (hu : 0 ≤ u)
    (hsmall : 2 * ((S.card : ℝ) - 1) ≤ 2 * (g : ℝ) + (n : ℝ) - 2)
    (hlen : H.length γ ≤ u * (2 * Real.pi * ((S.card : ℝ) - 1))) :
    X ∈ physicalCommonBoundaryRatioEvent A g n u := by
  classical
  let f : Fin 1 → H.Primitive g n X := fun _ => γ
  have hi : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  have hs : ∀ e, H.simple (f e) := fun _ => H.planar_simple γ S hS
  have hd (e j : Fin 1) (h : e ≠ j) : T.disjoint (f e) (f j) := (h (Subsingleton.elim _ _)).elim
  obtain ⟨o, ho, _⟩ := T.orbit_partition X f hi hs hd
  let D := T.cut o
  let C := Cuts.cut o X f ho
  obtain ⟨U, hU, _, _⟩ := (T.planarSide_iff o X f ho hg 0 S).mp hS
  have hcomp : (T.cut o).components = 2 := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    have hleft := Finset.card_pos.mpr hU.1
    have hright := Finset.card_pos.mpr hU.2.1
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have hle := OneEdgeCut.components_le_two (T.cut o) (T.cut_connected o)
    omega
  have hTwo : TwoSide D := ⟨hcomp, fun e => by
    have he : e = 0 := Subsingleton.elim _ _
    subst e
    exact OneEdgeCut.endpoints_ne D (T.cut_connected o) hcomp⟩
  have hphysical : PhysicalCommonBoundary A f := by
    refine ⟨?_, ?_⟩
    · simpa only [Nat.card_fin, hcomp] using Nat.card_congr C.componentEquiv
    · intro e K
      let c := C.componentEquiv K
      have hK : C.componentEquiv.symm c = K := C.componentEquiv.symm_apply_apply K
      rw [← hK, ← actual_cut_component_region A T o X f ho C c,
        (Cuts.region o X f ho c).frontier_image]
      obtain ⟨q, hq⟩ := CutGraphData.edgeVertex_surjective D (by norm_num) (T.cut_connected o) c
      let j := (C.halfSideEquiv c).symm ⟨q, hq⟩
      intro p hp
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rw [C.boundary_eq c j]
      exact hp
  obtain ⟨K₀, hK₀⟩ := planar_component_area A T AC Cuts hg f (hs 0) hphysical S hS
  let O : TwoSideOrbit T g n 1 := ⟨o, hTwo⟩
  let hOne : 0 < (1 : ℕ) := by norm_num
  let v := (orderedOrbitRealization T hOne O).vertices
  let a (b : Fin 2) := 2 * Real.pi * (orbitSideComplexity T hOne O b : ℝ)
  let Aₖ := 2 * Real.pi * ((S.card : ℝ) - 1)
  have ha (K : ConnectedComponents (cutComplement A f)) :
      ((A.model g n X).surface.area (physicalComponentRegion A f K)).toReal =
        a (v (C.componentEquiv K)) := by
    let c := C.componentEquiv K
    have hk : C.componentEquiv.symm c = K := C.componentEquiv.symm_apply_apply K
    have hv : v.symm (v c) = c := v.symm_apply_apply c
    rw [← hk, ← actual_cut_component_region A T o X f ho C c,
      (Cuts.region o X f ho c).area_image, C.componentEquiv.apply_symm_apply]
    change _ = a (v c)
    have he := original_side_area T hOne O C (v c)
    change ((C.piece (v.symm (v c))).model.surface.area univ).toReal = a (v c) at he
    rw [hv] at he
    exact he
  let b₀ := v (C.componentEquiv K₀)
  have ha₀ : a b₀ = Aₖ := (ha K₀).symm.trans hK₀
  have hSsum : a 0 + a 1 = 2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2) := by
    have hs := orbit_side_complexity_sum T hOne O
    have hs' : (orbitSideComplexity T hOne O 0 : ℝ) + (orbitSideComplexity T hOne O 1 : ℝ)
        = (complexity g n : ℝ) := by exact_mod_cast hs
    simp only [complexity, Nat.cast_sub (show 2 ≤ 2 * g + n by omega),
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hs'
    dsimp only [a]
    rw [← mul_add, hs']
  have hsmall' : 2 * Aₖ ≤ a 0 + a 1 := by
    rw [hSsum, show 2 * Aₖ = 2 * Real.pi * (2 * ((S.card : ℝ) - 1)) by dsimp [Aₖ]; ring]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity)
  have hbits (b : Fin 2) : b = 0 ∨ b = 1 := by
    have h : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
    rcases h with h | h
    · exact Or.inl (Fin.ext (by simpa using h))
    · exact Or.inr (Fin.ext (by simpa using h))
  have hb₀ := hbits b₀
  have ha_min (b : Fin 2) : Aₖ ≤ a b := by
    rcases hbits b with rfl | rfl
    · rcases hb₀ with h | h
      · simpa only [h] using ha₀.ge
      · rw [h] at ha₀
        linarith only [hsmall', ha₀]
    · rcases hb₀ with h | h
      · rw [h] at ha₀
        linarith only [hsmall', ha₀]
      · simpa only [h] using ha₀.ge
  refine ⟨1, hOne, f, hi, (fun e => (AC.simple_iff g n X (f e)).mp (hs e)),
    (fun e j h => (h (Subsingleton.elim _ _)).elim), hphysical, ?_⟩
  intro K
  rw [Fin.sum_univ_one, ha]
  exact hlen.trans (mul_le_mul_of_nonneg_left (ha_min _) hu)

/-- Positive bounded cap marks force the planar side to occupy at most
half the full area, at the actual saddle and original cusp count. -/
theorem dense_bounded_mark_at_most_half_complexity (n : ℕ → ℕ)
    (hn : DenseGrowth n) (M : ℝ) :
    ∀ᶠ g in atTop, ∀ k : ℕ, capMark g (n g) k ≤ M →
      2 * ((k : ℝ) - 1) ≤ 2 * (g : ℝ) + (n g : ℝ) - 2 := by
  have hratio := (actual_epsilon_cusp_genus_ratio n hn).eventually_const_lt
    (show (1 : ℝ) < 5 / 2 by norm_num)
  filter_upwards [hratio, eventually_ge_atTop (1 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * M)] with
    g hr hg hng hgM
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have he : 0 < denseEpsilon g (n g) := by
    unfold denseEpsilon
    exact sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr
      (general_planar_saddle_mem g (n g) hg hng).2)
  have hr' := (lt_div_iff₀ (show 0 < (g : ℝ) by positivity)).mp hr
  intro k hk
  have h : 2 * ((k : ℝ) - 1) ≤ n g := by
    apply le_of_mul_le_mul_left _ he
    unfold capMark at hk
    nlinarith only [hk, hr', hgM]
  linarith only [h, hg']


include AC Cuts
set_option maxHeartbeats 1800000 in
-- Combines the original Q.1 event with the all-length large-mark tail.
/-- The physical common-boundary ratio test and the original all-mark
score test agree simultaneously across a bounded window, outside a
single measurable WP event of arbitrarily small probability. -/
theorem subcubic_common_boundary_ratio_iff_cap_score
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (W η : ℝ) (hW : 0 < W) (hη : 0 < η) :
    ∃ E : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (E g)) ∧ ∀ᶠ g in atTop,
        wpProbability G g (n g) (E g) ≤ ENNReal.ofReal η ∧
        ∀ X ∉ E g, ∀ t ∈ Icc (0 : ℝ) W,
          X ∈ physicalCommonBoundaryRatioEvent A g (n g)
              (t / (2 * Real.pi * denseS P g (n g))) ↔
            0 < capScoreCount H X t univ := by
  obtain ⟨c, hc, hQ₁⟩ := original_q_common_boundary_measurable_exclusion A T AC Cuts MI RG
  let U := fun g => W / (2 * Real.pi * denseS P g (n g))
  have hU : ∀ᶠ g in atTop, U g ∈ Ioc (0 : ℝ) (c * denseEpsilon g (n g)) := by
    have hcπ : 0 < 2 * Real.pi * c := by positivity
    filter_upwards [(subcubic_epsilonS_tendsto P n hn hsub).eventually_ge_atTop
      (W / (2 * Real.pi * c)), eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hscale hg hng
    have hp := dense_parameters_positive P g (n g) hg hng
    have hden : 0 < 2 * Real.pi * denseS P g (n g) :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) hp.2.2.2.2
    refine ⟨div_pos hW hden, ?_⟩
    apply (div_le_iff₀ hden).mpr
    have h := (div_le_iff₀ hcπ).mp hscale
    nlinarith only [h]
  obtain ⟨E₁, hE₁, hlim₁, hcover⟩ := hQ₁ id n tendsto_id hn U hU
  obtain ⟨D, hD, htail⟩ := subcubic_capScoreCount_and_longWaist_probabilities H T MI n hn hsub W
  let M := 4 * (1 + 2 * D * W ^ 2 / η)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlarge : D * W ^ 2 * Real.exp (-M / 4) ≤ η / 2 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have he := Real.add_one_le_exp (M / 4)
    have he' : 2 * D * W ^ 2 / η ≤ Real.exp (M / 4) := by
      dsimp only [M] at he
      linarith only [he]
    have h := (div_le_iff₀ hη).mp he'
    nlinarith only [h]
  let E₂ := fun g => {X : G.Moduli g (n g) (fun _ => 0) |
    0 < capScoreCount H X W (Ioi M)}
  refine ⟨fun g => E₁ g ∪ E₂ g, fun g => (hE₁ g).union
    (measurableSet_lt measurable_const (capScoreCount_measurable H g (n g) W _)), ?_⟩
  filter_upwards [hcover, hlim₁.eventually_lt_const (ENNReal.ofReal_pos.mpr (by positivity :
    0 < η / 2)), htail, dense_bounded_mark_at_most_half_complexity n hn M,
    eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with
    g hcover hprob₁ htail hsmall hg hng
  have hprob₂ : wpProbability G g (n g) (E₂ g) ≤ ENNReal.ofReal (η / 2) := by
    change wpProbability G g (n g)
      {X : G.Moduli g (n g) (fun _ => 0) | 0 < capScoreCount H X W (Ioi M)} ≤ _
    rw [capScoreCount_high_mark_event_eq_longWaistEvent H hg hng]
    exact ((htail W ⟨hW.le, le_rfl⟩).2 M hM).trans (ENNReal.ofReal_le_ofReal hlarge)
  have hηadd : ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  refine ⟨(measure_union_le _ _).trans ((add_le_add hprob₁.le hprob₂).trans_eq hηadd), ?_⟩
  intro X hX t ht
  have hX₁ : X ∉ E₁ g := fun h => hX (Or.inl h)
  have hX₂ : X ∉ E₂ g := fun h => hX (Or.inr h)
  let u := t / (2 * Real.pi * denseS P g (n g))
  have hp := dense_parameters_positive P g (n g) hg hng
  have hden : 0 < 2 * Real.pi * denseS P g (n g) :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) hp.2.2.2.2
  have huU : u ≤ U g := div_le_div_of_nonneg_right ht.2 hden.le
  have hnot : X ∉ physicalCommonBoundaryCompetingEvent A g (n g) u := by
    rintro ⟨r, hr, f, hfinj, hsimple, hdisj, hphys, hnp, harea⟩
    apply hX₁
    apply hcover
    exact ⟨r, hr, f, hfinj, hsimple, hdisj, hphys, hnp, fun K =>
      (harea K).trans (mul_le_mul_of_nonneg_right huU ENNReal.toReal_nonneg)⟩
  refine ⟨fun hcut => physical_ratio_event_waist_score A T AC Cuts hg hng X t hcut hnot, ?_⟩
  intro hpos
  obtain ⟨γ, S, hS, hscore, _⟩ := (capScoreCount_pos_iff H hg hng X t univ).mp hpos
  have hmark : capMark g (n g) S.card ≤ M := by
    by_contra! hmark
    exact hX₂ ((capScoreCount_pos_iff H hg hng X W (Ioi M)).mpr
      ⟨γ, S, hS, hscore.trans ht.2, hmark⟩)
  have hnrm : u * (2 * Real.pi * ((S.card : ℝ) - 1)) =
      capScoreRadius P g (n g) S.card t := by
    unfold u capScoreRadius
    field_simp [Real.pi_ne_zero, hp.2.2.2.2.ne']
  apply physical_ratio_event_of_planar_waist A T AC Cuts hg γ S hS u
    (div_nonneg ht.1 hden.le) (hsmall S.card hmark)
  rw [hnrm]
  exact (capScore_le_iff_length_le P hg hng (H.planar_stable γ S hS) t _).mp hscore

omit AC Cuts

/-- The actual geodesic Cheeger infimum is computed by the nonnegative
thresholds met by a physical common-boundary cut. An empty cut family
gives the value infinity. -/
def commonBoundaryCheegerInf {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ⨅ q : {u : ℝ // 0 ≤ u ∧ X ∈ physicalCommonBoundaryRatioEvent A g n u},
    ENNReal.ofReal q.val

/-- A strict threshold does not require a minimizer for the geodesic
infimum. The corresponding witness is a cut passing a smaller threshold. -/
theorem commonBoundaryCheegerInf_lt_iff {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (w : ℝ) (hw : 0 ≤ w) :
    commonBoundaryCheegerInf A X < ENNReal.ofReal w ↔
      ∃ u ∈ Ico (0 : ℝ) w, X ∈ physicalCommonBoundaryRatioEvent A g n u := by
  unfold commonBoundaryCheegerInf
  rw [iInf_lt_iff]
  constructor
  · rintro ⟨⟨u, hu, hcut⟩, h⟩
    exact ⟨u, ⟨hu, lt_of_not_ge (fun hle =>
      h.not_ge (ENNReal.ofReal_le_ofReal hle))⟩, hcut⟩
  · rintro ⟨u, ⟨hu, huw⟩, hcut⟩
    refine ⟨⟨u, hu, hcut⟩, ?_⟩
    exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hw] using huw)


/-- On the physical comparison event, the strict rescaled geodesic
threshold is exactly the existence of a strictly lower cap score.
The statement works at all thresholds in the same window. -/
theorem commonBoundaryCheegerInf_lt_iff_capScore {g n : ℕ}
    (hg : 1 ≤ g) (hn : 2 ≤ n) (X : G.Moduli g n (fun _ => 0))
    (W : ℝ)
    (hcmp : ∀ t ∈ Icc (0 : ℝ) W, X ∈ physicalCommonBoundaryRatioEvent A g n
      (t / (2 * Real.pi * denseS P g n)) ↔ 0 < capScoreCount H X t univ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) W) :
    commonBoundaryCheegerInf A X < ENNReal.ofReal (t / (2 * Real.pi * denseS P g n)) ↔
      ∃ s ∈ Ico (0 : ℝ) t, 0 < capScoreCount H X s univ := by
  let D := 2 * Real.pi * denseS P g n
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (dense_parameters_positive P g n hg hn).2.2.2.2
  change _ < ENNReal.ofReal (t / D) ↔ _
  rw [commonBoundaryCheegerInf_lt_iff A X _ (div_nonneg ht.1 hD.le)]
  constructor
  · rintro ⟨u, ⟨hu, hut⟩, hc⟩
    let s := u * D
    have hs : s ∈ Ico (0 : ℝ) t :=
      ⟨mul_nonneg hu hD.le, (lt_div_iff₀ hD).mp hut⟩
    refine ⟨s, hs, (hcmp s ⟨hs.1, hs.2.le.trans ht.2⟩).mp ?_⟩
    change X ∈ physicalCommonBoundaryRatioEvent A g n (s / D)
    rwa [show s / D = u from mul_div_cancel_right₀ _ hD.ne']
  · rintro ⟨s, ⟨hs, hst⟩, hc⟩
    exact ⟨s / D, ⟨div_nonneg hs hD.le, div_lt_div_of_pos_right hst hD⟩,
      (hcmp s ⟨hs, hst.le.trans ht.2⟩).mpr hc⟩

end WP.V5.EndpointWaists
