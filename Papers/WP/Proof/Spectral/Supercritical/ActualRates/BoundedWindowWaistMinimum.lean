import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCheeger
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.AllTypeScoreLaw
import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.PhysicalSource

/-! The original bounded-ratio window of L.2 is exhausted by single
planar waists of bounded cusp type on one actual WP event. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory WP WP.External WP.RandomGeometry
open scoped Classical ENNReal BigOperators _root_.Topology

namespace WP.V5.Stage1.SupercriticalActualRates
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.CommonBoundary
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.V5.Stage1.SupercriticalPlanarScore
open WP.V5.DenseGeometry WP.V5.DenseCapCount

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u, v, w, z} G H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)

include T AC Cuts MI RG in
/-- The last L.2 geometric comparison on the actual bounded-density WP
law. A fixed cusp truncation is chosen before sampling, and one event
covers all thresholds in the original `Q^(-1/2)` window. -/
private theorem original_bounded_ratio_window_with_type_tail
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g)
    (W ε : ℝ) (hW : 0 < W) (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      ∀ᶠ g in atTop, (wpProbability G g (n g)).real (Bad g) ≤ ε ∧
        ∀ X ∉ Bad g, ∀ t ∈ Icc (0 : ℝ) W,
          (∀ (γ : H.Primitive g (n g) X) (S : Finset (Fin (n g))),
            H.planarSide γ = some S →
            H.length γ ≤ scoreWaistRadius g (n g) S.card (2 * Real.pi * t) →
            S.card ≤ K) ∧
          (X ∈ physicalCommonBoundaryRatioEvent A g (n g)
              (t / Real.sqrt (primitivePlanarEffectiveScale g (n g))) ↔
            ∃ (γ : H.Primitive g (n g) X) (S : Finset (Fin (n g))),
              H.planarSide γ = some S ∧ S.card ≤ K ∧
                H.length γ ≤ scoreWaistRadius g (n g) S.card (2 * Real.pi * t)) := by
  let Q g := primitivePlanarEffectiveScale g (n g)
  let U g := W / Real.sqrt (Q g)
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hSQ := Real.tendsto_sqrt_atTop.comp hQ
  have hU : Tendsto U atTop (𝓝 0) := hSQ.const_div_atTop W
  have hu : ∀ᶠ g in atTop, 0 < U g := by
    filter_upwards [hQ.eventually_gt_atTop 0] with g hq
    exact div_pos hW (Real.sqrt_pos.mpr hq)
  have hCusp := pants_fast_cusps_tendsto_atTop n hn
  obtain ⟨E, hE, hELim, hExcl⟩ := original_physical_common_boundary_measurable_exclusion
    A T AC Cuts MI RG M hM id n tendsto_id hCusp hDensity U hu hU
  obtain ⟨J, hJ⟩ := scoreBadEvent_small H T MI n hn M hM hDensity (2 * Real.pi * W) (by positivity)
    (ε / 2) (half_pos hε)
  let K := J + 1 + 1
  let F g := scoreBadEvent H n (2 * Real.pi * W) (J + 1) g
  have hF (g : ℕ) : MeasurableSet (F g) :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum _ (fun k _ => H.measurable_planarCount g (n g) k _))
  have hER : Tendsto (fun g => (wpProbability G g (n g)).real (E g)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def, id_eq] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hELim
  refine ⟨K, by dsimp [K]; omega, fun g => E g ∪ F g, fun g => (hE g).union (hF g), ?_⟩
  filter_upwards [hExcl, hER.eventually_lt_const (half_pos hε), hJ (J + 1) (by omega),
    hQ.eventually_gt_atTop 0, eventually_ge_atTop K] with g hBg hgE hgF hq hgK
  have hg : 1 ≤ g := by dsimp [K] at hgK; omega
  have hSQPos : 0 < Real.sqrt (Q g) := Real.sqrt_pos.mpr hq
  have hBad : (wpProbability G g (n g)).real (E g ∪ F g) ≤ ε := by
    let _ := wpProbability_isFinite G g (n g)
    exact (measureReal_union_le _ _).trans (by linarith)
  refine ⟨hBad, ?_⟩
  intro X hX t ht
  let u := t / Real.sqrt (Q g)
  have hu₀ : 0 ≤ u := div_nonneg ht.1 hSQPos.le
  have huU : u ≤ U g := div_le_div_of_nonneg_right ht.2 hSQPos.le
  have hNo : X ∉ physicalCommonBoundaryCompetingEvent A g (n g) u := by
    rintro ⟨r, hr, f, hi, hsi, hdi, hcut, hType, hRatio⟩
    apply hBg X (fun hx => hX (Or.inl hx))
    exact ⟨r, hr, f, hi, hsi, hdi, hcut, hType, fun c => (hRatio c).trans
      (mul_le_mul_of_nonneg_right huU ENNReal.toReal_nonneg)⟩
  have hRad (k : ℕ) : scoreWaistRadius g (n g) k (2 * Real.pi * t) = u * (2 * Real.pi * ((k : ℝ)-1)) := by
    unfold scoreWaistRadius u Q
    ring
  have hSmall (γ : H.Primitive g (n g) X) (S : Finset (Fin (n g)))
      (hS : H.planarSide γ = some S)
      (hLen : H.length γ ≤ scoreWaistRadius g (n g) S.card (2 * Real.pi * t)) :
      S.card ≤ K := by
    by_contra! hLarge
    have hBounds : S.card ∈ Finset.Icc (J + 1 + 2) (n g) :=
      Finset.mem_Icc.mpr ⟨by dsimp [K] at hLarge; omega, by simpa using Finset.card_le_univ S⟩
    have hLenW : H.length γ ≤ scoreWaistRadius g (n g) S.card (2 * Real.pi * W) := by
      apply hLen.trans
      unfold scoreWaistRadius
      have hCard : (2 : ℝ) ≤ S.card := by exact_mod_cast H.planar_stable _ S hS
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity))
          (by linarith [hCard])) hSQPos.le
    have hCount : 0 < H.planarCount X S.card (scoreWaistRadius g (n g) S.card (2 * Real.pi * W)) := by
      rw [H.planarCount_eq_card, Finset.card_pos]
      exact ⟨γ, (H.mem_shortPlanar _ _ _ _).mpr ⟨hLenW, S, hS, rfl⟩⟩
    have hLe : H.planarCount X S.card (scoreWaistRadius g (n g) S.card (2 * Real.pi * W)) ≤
        largeTypeScoreCount H X (J + 1) (2 * Real.pi * W) := Finset.single_le_sum
      (f:=fun k => H.planarCount X k (scoreWaistRadius g (n g) k (2 * Real.pi * W)))
      (fun _ _ => Nat.zero_le _) hBounds
    exact hX (Or.inr (hCount.trans_le hLe))
  refine ⟨hSmall, ?_⟩
  constructor
  · rintro ⟨r, hr, f, hi, hsi, hdi, hcut, hRatio⟩
    have hplanar : ¬ (r = 1 → ∀ e, H.planarSide (f e) = none) := fun h =>
      hNo ⟨r, hr, f, hi, hsi, hdi, hcut, h, hRatio⟩
    push Not at hplanar
    obtain ⟨rfl, e, he⟩ := hplanar
    have he0 : e = 0 := Subsingleton.elim _ _
    subst e
    obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.mp he
    obtain ⟨c, hc⟩ := planar_component_area A T AC Cuts hg f
      ((AC.simple_iff g (n g) X (f 0)).mpr (hsi 0)) hcut S hS
    have hLen := hRatio c
    rw [hc, Fin.sum_univ_one, ←hRad] at hLen
    exact ⟨f 0, S, hS, hSmall (f 0) S hS hLen, hLen⟩
  · rintro ⟨γ, S, hS, hK, hLen⟩
    have hSize : (S.card : ℝ) ≤ g := by exact_mod_cast hK.trans hgK
    apply physical_ratio_event_of_planar_waist A T AC Cuts hg γ S hS u hu₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (n g)])
    exact hLen.trans_eq (hRad _)

include T AC Cuts MI RG in
/-- The last L.2 geometric comparison on the actual bounded-density WP
law. A fixed cusp truncation is chosen before sampling, and one event
covers all thresholds in the original `Q^(-1/2)` window. -/
theorem original_supercritical_bounded_ratio_window_iff_single_waist
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g)
    (W ε : ℝ) (hW : 0 < W) (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      ∀ᶠ g in atTop, (wpProbability G g (n g)).real (Bad g) ≤ ε ∧
        ∀ X ∉ Bad g, ∀ t ∈ Icc (0 : ℝ) W,
          X ∈ physicalCommonBoundaryRatioEvent A g (n g)
            (t / Real.sqrt (primitivePlanarEffectiveScale g (n g))) ↔
          ∃ (γ : H.Primitive g (n g) X) (S : Finset (Fin (n g))),
            H.planarSide γ = some S ∧ S.card ≤ K ∧
              H.length γ ≤ scoreWaistRadius g (n g) S.card (2 * Real.pi * t) := by
  obtain ⟨K, hK, Bad, hBad, hGood⟩ := original_bounded_ratio_window_with_type_tail
    A T AC Cuts MI RG n hn M hM hDensity W ε hW hε
  exact ⟨K, hK, Bad, hBad, hGood.mono fun _ h => ⟨h.1, fun X hX t ht => (h.2 X hX t ht).2⟩⟩

include T AC Cuts MI RG in
/-- On the same WP high-probability windows, the geodesic cut threshold
coincides with the positive count of all original planar cap scores.
The normalized threshold uses the smaller-side area `2π(k−1)`. -/
theorem original_supercritical_ratio_window_iff_cap_score
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g)
    (W ε : ℝ) (hW : 0 < W) (hε : 0 < ε) :
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      ∀ᶠ g in atTop, (wpProbability G g (n g)).real (Bad g) ≤ ε ∧
        ∀ X ∉ Bad g, ∀ t ∈ Icc (0 : ℝ) W,
          X ∈ physicalCommonBoundaryRatioEvent A g (n g)
            (t / (2 * Real.pi * denseS P g (n g))) ↔
          0 < capScoreCount H X t univ := by
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨K, hK, Bad, hBad, hGood⟩ := original_bounded_ratio_window_with_type_tail
    A T AC Cuts MI RG n hn M hM hDensity (W / (2 * Real.pi)) ε (div_pos hW hπ) hε
  refine ⟨Bad, hBad, ?_⟩
  filter_upwards [hGood, eventually_ge_atTop 1, WP.Spectral.fast_cusps_eventually_two n hn]
    with g hGood hg hk
  refine ⟨hGood.1, ?_⟩
  intro X hX t ht
  let q := primitivePlanarEffectiveScale g (n g)
  let d := Real.sqrt q
  let s := denseS P g (n g)
  have hp := dense_parameters_positive P g (n g) hg hk
  have hd : 0 < d := Real.sqrt_pos.mpr hp.2.2.1
  have hs : 0 < s := hp.2.2.2.2
  have hds : d ≤ s := by
    apply Real.sqrt_le_sqrt
    exact le_mul_of_one_le_right hp.2.2.1.le
      (areaMoment_two_ge_one P _ ⟨hp.1.1.le, hp.1.2⟩)
  let a := t / (2 * Real.pi * s)
  have ha : a * d ∈ Icc (0 : ℝ) (W / (2 * Real.pi)) := by
    refine ⟨mul_nonneg (div_nonneg ht.1 (mul_pos hπ hs).le) hd.le, ?_⟩
    calc
      a * d ≤ a * s := mul_le_mul_of_nonneg_left hds (div_nonneg ht.1 (mul_pos hπ hs).le)
      _ = t / (2 * Real.pi) := by
        unfold a
        field_simp [hs.ne', hπ.ne']
      _ ≤ W / (2 * Real.pi) := div_le_div_of_nonneg_right ht.2 hπ.le
  have hRad (k : ℕ) :
      scoreWaistRadius g (n g) k (2 * Real.pi * (a * d)) = capScoreRadius P g (n g) k t := by
    change (2 * Real.pi * (a * d)) * ((k : ℝ) - 1) / d = t * ((k : ℝ) - 1) / s
    unfold a
    field_simp [hd.ne', hs.ne', hπ.ne', Real.pi_ne_zero]
  obtain ⟨hSmall, hWindow⟩ := hGood.2 X hX (a * d) ha
  change (X ∈ physicalCommonBoundaryRatioEvent A g (n g) (a * d / d) ↔ _) at hWindow
  simp only [mul_div_cancel_right₀ _ hd.ne', hRad] at hWindow
  change X ∈ physicalCommonBoundaryRatioEvent A g (n g) a ↔ _
  rw [hWindow, capScoreCount_pos_iff H hg hk]
  constructor
  · rintro ⟨γ, S, hS, _, hL⟩
    exact ⟨γ, S, hS, (capScore_le_iff_length_le P hg hk (H.planar_stable γ S hS) t _).mpr hL,
      mem_univ _⟩
  · rintro ⟨γ, S, hS, hL, _⟩
    have hL' := (capScore_le_iff_length_le P hg hk (H.planar_stable γ S hS) t _).mp hL
    exact ⟨γ, S, hS, hSmall γ S hS (hL'.trans_eq (hRad _).symm), hL'⟩

/-- A finite original waist family attains the common-boundary infimum
whenever that infimum is in the bounded score window. -/
private theorem actual_bounded_ratio_window_attained
    {g n K : ℕ} (X : G.Moduli g n (fun _ => 0)) (W : ℝ) (hW : 0 < W)
    (hQ : 0 < primitivePlanarEffectiveScale g n)
    (hWindow : ∀ t ∈ Icc (0 : ℝ) W,
      X ∈ physicalCommonBoundaryRatioEvent A g n (t / Real.sqrt (primitivePlanarEffectiveScale g n)) ↔
      ∃ (γ : H.Primitive g n X) (S : Finset (Fin n)), H.planarSide γ = some S ∧ S.card ≤ K ∧
        H.length γ ≤ scoreWaistRadius g n S.card (2 * Real.pi * t))
    (hInside : commonBoundaryCheegerInf A X <
      ENNReal.ofReal (W / Real.sqrt (primitivePlanarEffectiveScale g n))) :
    ∃ (γ : H.Primitive g n X) (S : Finset (Fin n)), H.planarSide γ = some S ∧ S.card ≤ K ∧
      H.length γ ≤ scoreWaistRadius g n S.card (2 * Real.pi * W) ∧
      commonBoundaryCheegerInf A X = ENNReal.ofReal (H.length γ / (2 * Real.pi * ((S.card : ℝ)-1))) ∧
      X ∈ physicalCommonBoundaryRatioEvent A g n (H.length γ / (2 * Real.pi * ((S.card : ℝ)-1))) := by
  let Q := primitivePlanarEffectiveScale g n
  let d := Real.sqrt Q
  let w := W / d
  let area (k : ℕ) := 2 * Real.pi * ((k : ℝ)-1)
  have hd : 0 < d := Real.sqrt_pos.mpr hQ
  have hw : 0 < w := div_pos hW hd
  have hArea {γ : H.Primitive g n X} {S : Finset (Fin n)} (hS : H.planarSide γ = some S) :
      0 < area S.card := by
    have h := H.planar_stable γ S hS
    have hR : (2 : ℝ) ≤ S.card := by exact_mod_cast h
    exact mul_pos (by positivity) (by linarith)
  have hRad (t : ℝ) (k : ℕ) : scoreWaistRadius g n k (2 * Real.pi * t) = t / d * area k := by
    unfold scoreWaistRadius area d Q
    ring
  have hRatio (u : ℝ) (hu : u ∈ Icc (0 : ℝ) w) :
      X ∈ physicalCommonBoundaryRatioEvent A g n u ↔
        ∃ (γ : H.Primitive g n X) (S : Finset (Fin n)), H.planarSide γ = some S ∧ S.card ≤ K ∧
          H.length γ ≤ u * area S.card := by
    have h := hWindow (u * d) ⟨mul_nonneg hu.1 hd.le, (le_div_iff₀ hd).mp hu.2⟩
    change (X ∈ physicalCommonBoundaryRatioEvent A g n (u * d / d) ↔ _) at h
    simp_rw [hRad, mul_div_cancel_right₀ _ hd.ne'] at h
    exact h
  let F := (Finset.Icc 2 K).biUnion (fun k => H.shortPlanar X k (scoreWaistRadius g n k (2 * Real.pi * W)))
  have hF (γ : H.Primitive g n X) : γ ∈ F ↔ ∃ S : Finset (Fin n), H.planarSide γ = some S ∧ S.card ≤ K ∧
      H.length γ ≤ w * area S.card := by
    unfold F
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨k, hk, hγ⟩
      obtain ⟨hL, S, hS, hkS⟩ := (H.mem_shortPlanar _ _ _ _).mp hγ
      subst k
      exact ⟨S, hS, (Finset.mem_Icc.mp hk).2, hL.trans_eq (hRad W _)⟩
    · rintro ⟨S, hS, hK, hL⟩
      refine ⟨S.card, Finset.mem_Icc.mpr ⟨H.planar_stable γ S hS, hK⟩, ?_⟩
      exact (H.mem_shortPlanar _ _ _ _).mpr ⟨hL.trans_eq (hRad W _).symm, S, hS, rfl⟩
  have hNonempty : F.Nonempty := by
    obtain ⟨u, hu, hCut⟩ := (commonBoundaryCheegerInf_lt_iff A X w hw.le).mp hInside
    obtain ⟨γ, S, hS, hK, hL⟩ := (hRatio u ⟨hu.1, hu.2.le⟩).mp hCut
    exact ⟨γ, (hF γ).mpr ⟨S, hS, hK, hL.trans (mul_le_mul_of_nonneg_right hu.2.le (hArea hS).le)⟩⟩
  let rate (γ : H.Primitive g n X) := H.length γ / area ((H.planarSide γ).getD ∅).card
  obtain ⟨γ, hγ, hLeast⟩ := Finset.exists_min_image F rate hNonempty
  obtain ⟨S, hS, hK, hL⟩ := (hF γ).mp hγ
  have hEqRate (β : H.Primitive g n X) (U : Finset (Fin n)) (hU : H.planarSide β = some U) :
      rate β = H.length β / area U.card := by simp [rate, hU]
  let a := H.length γ / area S.card
  have ha₀ : 0 ≤ a := div_nonneg (H.length_pos γ).le (hArea hS).le
  have haW : a ≤ w := (div_le_iff₀ (hArea hS)).mpr hL
  have hCutA : X ∈ physicalCommonBoundaryRatioEvent A g n a := (hRatio a ⟨ha₀, haW⟩).mpr
    ⟨γ, S, hS, hK, (div_le_iff₀ (hArea hS)).mp le_rfl⟩
  refine ⟨γ, S, hS, hK, hL.trans_eq (hRad W _).symm, ?_, hCutA⟩
  apply le_antisymm
  · exact iInf_le (fun q : {u : ℝ // 0 ≤ u ∧ X ∈ physicalCommonBoundaryRatioEvent A g n u} =>
      ENNReal.ofReal q.val) ⟨a, ha₀, hCutA⟩
  · by_contra! hInf
    obtain ⟨u, hu, hCut⟩ := (commonBoundaryCheegerInf_lt_iff A X a ha₀).mp hInf
    have huW : u ≤ w := hu.2.le.trans haW
    obtain ⟨β, U, hU, hUK, hUL⟩ := (hRatio u ⟨hu.1, huW⟩).mp hCut
    have hβ := (hF β).mpr ⟨U, hU, hUK, hUL.trans (mul_le_mul_of_nonneg_right huW (hArea hU).le)⟩
    have hMin := hLeast β hβ
    rw [hEqRate γ S hS, hEqRate β U hU] at hMin
    exact hu.2.not_ge (hMin.trans ((div_le_iff₀ (hArea hU)).mpr hUL))

include T AC Cuts MI RG in
/-- In the original bounded `Q^(-1/2)` window, the geodesic
common-boundary minimum is attained by one planar waist of a fixed cusp
type, outside a single arbitrarily small original WP exception event. -/
theorem original_supercritical_bounded_ratio_window_waist_attainment
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g)
    (W ε : ℝ) (hW : 0 < W) (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      ∀ᶠ g in atTop, (wpProbability G g (n g)).real (Bad g) ≤ ε ∧
        ∀ X ∉ Bad g,
          commonBoundaryCheegerInf A X ≤ ENNReal.ofReal (W / Real.sqrt (primitivePlanarEffectiveScale g (n g))) →
          ∃ (γ : H.Primitive g (n g) X) (S : Finset (Fin (n g))),
            H.planarSide γ = some S ∧ S.card ≤ K ∧
            H.length γ ≤ scoreWaistRadius g (n g) S.card (2 * Real.pi * W) ∧
            commonBoundaryCheegerInf A X = ENNReal.ofReal (H.length γ / (2 * Real.pi * ((S.card : ℝ)-1))) ∧
            X ∈ physicalCommonBoundaryRatioEvent A g (n g) (H.length γ / (2 * Real.pi * ((S.card : ℝ)-1))) := by
  obtain ⟨K, hK, Bad, hBad, hGood⟩ := original_supercritical_bounded_ratio_window_iff_single_waist
    A T AC Cuts MI RG n hn M hM hDensity (W + 1) ε (by linarith) hε
  refine ⟨K, hK, Bad, hBad, ?_⟩
  filter_upwards [hGood, (primitive_planar_scale_tendsto_atTop n hn).eventually_gt_atTop 0] with g hG hg
  refine ⟨hG.1, ?_⟩
  intro X hX hInside
  have hd := Real.sqrt_pos.mpr hg
  have hInsideLarger : commonBoundaryCheegerInf A X <
      ENNReal.ofReal ((W + 1) / Real.sqrt (primitivePlanarEffectiveScale g (n g))) :=
    hInside.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (div_lt_div_of_pos_right (by linarith) hd))
  obtain ⟨γ, S, hS, hSK, _, hInf, hCut⟩ := actual_bounded_ratio_window_attained
    A X (W + 1) (by linarith) hg (hG.2 X hX) hInsideLarger
  rw [hInf] at hInside
  have hCard : (2 : ℝ) ≤ S.card := by exact_mod_cast H.planar_stable γ S hS
  have hArea : 0 < 2 * Real.pi * ((S.card : ℝ)-1) := by
    exact mul_pos (by positivity) (by linarith)
  have hRatio := (ENNReal.ofReal_le_ofReal_iff (div_nonneg hW.le hd.le)).mp hInside
  refine ⟨γ, S, hS, hSK, ?_, hInf, hCut⟩
  calc
    H.length γ ≤ W / Real.sqrt (primitivePlanarEffectiveScale g (n g)) *
        (2 * Real.pi * ((S.card : ℝ)-1)) := (div_le_iff₀ hArea).mp hRatio
    _ = scoreWaistRadius g (n g) S.card (2 * Real.pi * W) := by
      unfold scoreWaistRadius
      ring

end WP.V5.Stage1.SupercriticalActualRates
