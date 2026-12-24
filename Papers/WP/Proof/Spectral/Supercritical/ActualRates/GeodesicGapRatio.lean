import Papers.WP.Proof.Spectral.Supercritical.ActualRates.BoundedWindowWaistMinimum
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.CutGapFromM1
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.GenusReindex
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseGeodesicProbability
import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.LoopDeletion

/-! The geodesic part of (17.3) on one original WP sample. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Filter Set MeasureTheory WP WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.V5.CommonBoundary WP.V5.Stage1.SupercriticalPlanarScore
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PruningScoreLawTransfer
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open scoped NNReal ENNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u, v, w, z} G H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
  (hGraph : SourceGraphCertificates W₀) (R : SpectralClassicalRegularity W₀ hGraph)

private theorem scale_comparison (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) :
    ∀ᶠ g in atTop, supercriticalScale P g (n g) ≤ 2 * (physicalP * denseS P g (n g)) ∧
      physicalP * denseS P g (n g) ≤ 2 * supercriticalScale P g (n g) := by
  have hRatio := primitive_planar_scale_ratio_tendsto_one n (WP.Spectral.fast_cusps_eventually_two n hn)
  filter_upwards [hRatio.eventually (eventually_lt_nhds (show (1 : ℝ) < 4 by norm_num)),
    hRatio.eventually (eventually_gt_nhds (show (1 / 4 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1, WP.Spectral.fast_cusps_eventually_two n hn] with g hHi hLo hg hk
  have hp := pantsScale_positive g (n g) hg hk
  have hm := (dense_parameters_positive P g (n g) hg hk).2.2.2.1
  have hP : 0 ≤ physicalP := by unfold physicalP; positivity
  have hHiQ := (div_lt_iff₀ hp).mp hHi
  have hLoQ := (lt_div_iff₀ hp).mp hLo
  have hCompare (a b m : ℝ) (hb : 0 ≤ b) (hm : 0 ≤ m) (hab : a ≤ 4 * b) :
      Real.sqrt (a * m) ≤ 2 * Real.sqrt (b * m) := by
    calc
      _ ≤ Real.sqrt (4 * (b * m)) := Real.sqrt_le_sqrt (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hab hm)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        norm_num
  have hA : Real.sqrt (pantsScale g (n g) * areaMoment P 2 (primitiveSaddleX g (n g))) ≤
      2 * Real.sqrt (primitivePlanarEffectiveScale g (n g) * areaMoment P 2 (primitiveSaddleX g (n g))) :=
    hCompare _ _ _ (dense_parameters_positive P g (n g) hg hk).2.2.1.le hm.le (by linarith)
  have hB : Real.sqrt (primitivePlanarEffectiveScale g (n g) * areaMoment P 2 (primitiveSaddleX g (n g))) ≤
      2 * Real.sqrt (pantsScale g (n g) * areaMoment P 2 (primitiveSaddleX g (n g))) :=
    hCompare _ _ _ hp.le hm.le hHiQ.le
  unfold supercriticalScale denseS denseQ
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hA hP],
    by linarith only [mul_le_mul_of_nonneg_left hB hP]⟩

private theorem score_point_void_probability
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g)
    (t : ℝ≥0) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) = 0}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-((t : ℝ) ^ 2))))) := by
  apply (original_supercritical_physical_score_void H T C MI id n tendsto_id hn M hM hDensity t).congr'
  filter_upwards [eventually_ge_atTop 1, WP.Spectral.fast_cusps_eventually_two n hn] with g hg hk
  congr 1
  ext X
  change _ ↔ (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) = 0
  rw [originalSupercriticalScorePoint_prefix H hg hk]
  constructor
  · exact Finset.sum_eq_zero
  · intro hz k hk
    apply Nat.eq_zero_of_le_zero
    rw [← hz]
    exact Finset.single_le_sum
      (f := fun j => H.planarCount X (j + 2)
        ((t : ℝ) * ((j : ℝ) + 1) / (supercriticalScale P g (n g) / physicalP)))
      (fun _ _ => Nat.zero_le _) hk

include Cuts R in
/-- The original geodesic intermediate of (17.3), for the original
bounded-density regime. The finite-cut M.1 input supplies the Neumann
gaps. The compared observable (H) is the actual common-boundary infimum. -/
theorem source_supercritical_gap_geodesic_ratio_in_probability
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | δ < |sourceActualGap W₀ hGraph g (n g) X /
        (commonBoundaryCheegerInf A X).toReal - 1 / Real.pi|}) atTop (𝓝 0) := by
  obtain ⟨a, C_M, ha, hCM, hGap⟩ :=
    supercritical_cut_gap_event_of_finite_cut_m1 A T AC Cuts W₀ C MI RG hm1 n hn M hM hDensity
  have hSand := original_supercritical_prefix_sandwich_of_cut_gap_event A T AC Cuts W₀ hGraph R
    C MI n hn M hM hDensity a C_M ha hCM hGap
  obtain ⟨ζ, hζ₀, hζ₁, hζ⟩ := reciprocal_window_tolerance δ hδ
  have hζp : 0 < (1 - ζ : ℝ≥0) := tsub_pos_iff_lt.mpr hζ₁
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  by_cases htop : e = ∞
  · exact Eventually.of_forall fun g => htop ▸ le_top
  let ε := e.toReal / 3
  have hε : 0 < ε := div_pos (ENNReal.toReal_pos he.ne' htop) (by norm_num)
  have htail := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  obtain ⟨s, hs, htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail.eventually_lt_const hε)).exists
  let t : ℝ≥0 := ⟨s, hs.le⟩
  let U : ℝ≥0 := (2 * t + 1) / (1 - ζ)
  have hU : 0 < (U : ℝ) := NNReal.coe_pos.mpr (div_pos (by positivity) hζp)
  obtain ⟨E, _, hE⟩ := original_supercritical_ratio_window_iff_cap_score A T AC Cuts MI RG
    n hn M hM hDensity (U : ℝ) ε hU hε
  obtain ⟨S, _, hSLim, hS⟩ := hSand (2 * U) ζ hζ₀ hζ₁
  let V (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) = 0}
  have hVLim := score_point_void_probability T C MI n hn M hM hDensity t
  have hVP' : Tendsto (fun g => (wpProbability G g (n g)).real (V g)) atTop
      (𝓝 (Real.exp (-((t : ℝ) ^ 2)))) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hVLim
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hAInf := supercritical_scale_tendsto_atTop P id n ⟨tendsto_id, hn, M, hM, hDensity⟩
  filter_upwards [hE, hS, hSLim.eventually_lt_const hε,
    hVP'.eventually_lt_const htail, scale_comparison (P := P) n hn,
    hAInf.eventually_gt_atTop (8 * (U : ℝ)),
    eventually_ge_atTop 1, WP.Spectral.fast_cusps_eventually_two n hn]
    with g hEg hSg hSP hVP hScale hlarge hg hk
  let μ := wpProbability G g (n g)
  let _ := wpProbability_isFinite G g (n g)
  have hBad : μ (E g ∪ S g ∪ V g) ≤ e := by
    have hReal : μ.real (E g ∪ S g ∪ V g) ≤ e.toReal :=
      (measureReal_union_le _ _).trans (by
        have h := measureReal_union_le (μ := μ) (E g) (S g)
        dsimp only [ε] at hEg hSP hVP
        linarith only [h, hEg.1, hSP, hVP])
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal htop] using ENNReal.ofReal_le_ofReal hReal
  apply (measure_mono (t := E g ∪ S g ∪ V g) ?_).trans hBad
  intro X hX
  by_contra hGood
  have hXE : X ∉ E g := fun h => hGood (Or.inl (Or.inl h))
  have hXS : X ∉ S g := fun h => hGood (Or.inl (Or.inr h))
  have hXV : X ∉ V g := fun h => hGood (Or.inr h)
  let PS := physicalP * denseS P g (n g)
  let A_g := supercriticalScale P g (n g)
  have hAg : 0 < A_g := (by positivity : 0 ≤ 8 * (U : ℝ)).trans_lt hlarge
  have hPS : 0 < PS := mul_pos (by unfold physicalP; positivity)
    (dense_parameters_positive P g (n g) hg hk).2.2.2.2
  let b : ℝ≥0 := ⟨A_g / PS, (div_pos hAg hPS).le⟩
  let c : ℝ≥0 := ⟨PS / A_g, (div_pos hPS hAg).le⟩
  have hb : b ≤ 2 := (div_le_iff₀ hPS).mpr hScale.1
  have hc : c ≤ 2 := (div_le_iff₀ hAg).mpr hScale.2
  have hbc : c * b = 1 := by
    apply NNReal.coe_injective
    change (PS / A_g) * (A_g / PS) = 1
    field_simp [hAg.ne', hPS.ne']
  let Y := originalCapScorePoint H X univ
  let t' : ℝ≥0 := c * t
  have ht' : t' ≤ 2 * t := mul_le_mul_of_nonneg_right hc (by positivity)
  have hf : (1 - ζ) * U = 2 * t + 1 := by
    dsimp only [U]
    rw [mul_comm, div_mul_cancel₀ _ hζp.ne']
  have hScoreReadout (u : ℝ≥0) :
      (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow u) =
        Y.count ℝ≥0 (nnrealPrefixWindow (c * u)) := by
    rw [supercritical_score_prefix_eq_capCount H hg hk, originalCapScorePoint_prefix_count H hg hk]
    rfl
  have hFirst : orderedPoint Y 0 < (((1 - ζ) * U : ℝ≥0) : ℝ≥0∞) := by
    rw [hf]
    have hp : 0 < Y.count ℝ≥0 (nnrealPrefixWindow t') := by
      rw [← hScoreReadout t]
      exact Nat.pos_of_ne_zero hXV
    exact ((orderedPoint_le_iff Y 0 t').mpr hp).trans_lt
      (ENNReal.coe_lt_coe.mpr (ht'.trans_lt (by simp)))
  have hSpectrumReadout (u : ℝ≥0) :
      (sourceDenseSpectrumPoint W₀ hGraph R g (n g) X).count ℝ≥0 (nnrealPrefixWindow u) =
        (sourceDenseSpectrumPointAg W₀ hGraph R g (n g) X).count ℝ≥0 (nnrealPrefixWindow (b * u)) := by
    let hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    apply Nat.cast_injective (R := ℝ≥0∞)
    rw [original_Ag_prefix_measure A T AC W₀ hGraph R hg hk X hs,
      ← PointMeasure.count_spec]
    change (sourceDenseSpectrumPoint W₀ hGraph R g (n g) X).toMeasure (Iic u) = _
    rw [sourceDenseSpectrumPoint_prefix_measure W₀ hGraph R g (n g) hg hk X]
    congr 1
    ext z
    change z.val ≤ (u : ℝ) / PS ↔ z.val ≤ ((A_g / PS) * (u : ℝ)) / A_g
    rw [show ((A_g / PS) * (u : ℝ)) / A_g = (u : ℝ) / PS by field_simp [hAg.ne', hPS.ne']]
  have hsand (u : ℝ≥0) (hu : u ≤ U) :
      Y.count ℝ≥0 (nnrealPrefixWindow ((1 - ζ) * u)) ≤
        (sourceDenseSpectrumPoint W₀ hGraph R g (n g) X).count ℝ≥0 (nnrealPrefixWindow u) ∧
      (sourceDenseSpectrumPoint W₀ hGraph R g (n g) X).count ℝ≥0 (nnrealPrefixWindow u) ≤
        Y.count ℝ≥0 (nnrealPrefixWindow ((1 + ζ) * u)) := by
    have h := hSg X hXS (b * u)
      ((mul_le_mul_of_nonneg_right hb (show 0 ≤ u by positivity)).trans
        (mul_le_mul_of_nonneg_left hu (by positivity)))
    rw [← hSpectrumReadout u] at h
    simpa only [hScoreReadout, ← mul_assoc, mul_right_comm c (1 - ζ), mul_right_comm c (1 + ζ),
      hbc, one_mul] using h
  have hquarter : (U : ℝ) / PS < 1 / 4 := by
    have hBig : 8 * (U : ℝ) < A_g := hlarge
    have hAB : A_g ≤ 2 * PS := hScale.1
    exact (div_lt_iff₀ hPS).mpr (by linarith only [hBig, hAB])
  obtain ⟨_, _, hlo, hhi⟩ := source_gap_geodesic_ratio_bounds A W₀ hGraph R hg hk X U ζ hζ₁
    hquarter (hEg.2 X hXE) hsand hFirst
  exact (not_lt_of_ge (hζ _ hlo hhi)) hX

include Cuts R in
/-- The same original geodesic gap ratio for any cofinal genus sequence. -/
theorem source_supercritical_gap_geodesic_ratio_arbitrary_genus
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      {X | δ < |sourceActualGap W₀ hGraph (gs i) (ns i) X /
        (commonBoundaryCheegerInf A X).toReal - 1 / Real.pi|}) atTop (𝓝 0) := by
  obtain ⟨hgs, hfast, M, hM, hbound⟩ := hRegime
  exact supercritical_genus_reindex (fun g n => wpProbability G g n
    {X | δ < |sourceActualGap W₀ hGraph g n X / (commonBoundaryCheegerInf A X).toReal -
      1 / Real.pi|}) 0
    (fun n hn M hM hDensity => source_supercritical_gap_geodesic_ratio_in_probability
      A T AC Cuts W₀ hGraph R C MI RG hm1 n hn M hM hDensity δ hδ)
    gs ns hgs hfast M hM hbound

include Cuts in
/-- The actual geodesic Cheeger infimum tends to zero in WP probability
in the whole bounded-density regime, independently of the cut-piece
Neumann theorem. The event uses the original extended-real infimum. -/
theorem source_supercritical_geodesic_cheeger_tendsto_zero_in_probability
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ENNReal.ofReal δ < commonBoundaryCheegerInf A X}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  by_cases htop : e = ∞
  · exact Eventually.of_forall fun g => htop ▸ le_top
  let ε := e.toReal / 2
  have hε : 0 < ε := half_pos (ENNReal.toReal_pos he.ne' htop)
  have hLimit := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  obtain ⟨s, hs, htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hLimit.eventually_lt_const hε)).exists
  let t : ℝ≥0 := ⟨s, hs.le⟩
  have hW : 0 < 2 * (t : ℝ) + 1 := by positivity
  obtain ⟨E, _, hE⟩ := original_supercritical_ratio_window_iff_cap_score A T AC Cuts MI RG
    n hn M hM hDensity (2 * (t : ℝ) + 1) ε hW hε
  let V (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) = 0}
  have hVLim := score_point_void_probability T C MI n hn M hM hDensity t
  have hVP : Tendsto (fun g => (wpProbability G g (n g)).real (V g)) atTop
      (𝓝 (Real.exp (-((t : ℝ) ^ 2)))) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hVLim
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hA := supercritical_scale_tendsto_atTop P id n ⟨tendsto_id, hn, M, hM, hDensity⟩
  filter_upwards [hE, hVP.eventually_lt_const htail, scale_comparison (P := P) n hn,
    hA.eventually_gt_atTop (Real.pi * (t : ℝ) / δ),
    eventually_ge_atTop 1, WP.Spectral.fast_cusps_eventually_two n hn]
    with g hEg hVg hScale hLarge hg hk
  let μ := wpProbability G g (n g)
  let _ := wpProbability_isFinite G g (n g)
  have hBad : μ (E g ∪ V g) ≤ e := by
    have hReal : μ.real (E g ∪ V g) ≤ e.toReal :=
      (measureReal_union_le _ _).trans (by
        dsimp only [ε] at hEg hVg
        linarith only [hEg.1, hVg])
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal htop] using ENNReal.ofReal_le_ofReal hReal
  apply (measure_mono (t := E g ∪ V g) ?_).trans hBad
  intro X hX
  by_contra hGood
  have hXE : X ∉ E g := fun h => hGood (Or.inl h)
  have hXV : X ∉ V g := fun h => hGood (Or.inr h)
  let PS := physicalP * denseS P g (n g)
  let A_g := supercriticalScale P g (n g)
  have hAg : 0 < A_g := (by positivity : 0 ≤ Real.pi * (t : ℝ) / δ).trans_lt hLarge
  have hd := (dense_parameters_positive P g (n g) hg hk).2.2.2.2
  let r := (PS / A_g) * (t : ℝ)
  have hPS : 0 < PS := mul_pos (by unfold physicalP; positivity) hd
  have hr : 0 ≤ r := mul_nonneg (div_nonneg hPS.le hAg.le) t.property
  have hRatio : PS / A_g ≤ 2 := (div_le_iff₀ hAg).mpr hScale.2
  have hrW : r ≤ 2 * (t : ℝ) + 1 := (mul_le_mul_of_nonneg_right hRatio t.property).trans
    (le_add_of_nonneg_right (by norm_num))
  have hCount : 0 < capScoreCount H X r univ := by
    have hp : 0 < (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) :=
      Nat.pos_of_ne_zero hXV
    rw [supercritical_score_prefix_eq_capCount H hg hk] at hp
    exact hp
  let u := r / (2 * Real.pi * denseS P g (n g))
  have hu : 0 ≤ u := div_nonneg hr (by positivity)
  have hCut : X ∈ physicalCommonBoundaryRatioEvent A g (n g) u :=
    (hEg.2 X hXE r ⟨hr, hrW⟩).mpr hCount
  have hInf : commonBoundaryCheegerInf A X ≤ ENNReal.ofReal u :=
    iInf_le (fun q : {v : ℝ // 0 ≤ v ∧ X ∈ physicalCommonBoundaryRatioEvent A g (n g) v} =>
      ENNReal.ofReal q.val) ⟨u, hu, hCut⟩
  have huEq : u = Real.pi * (t : ℝ) / A_g := by
    unfold u r PS physicalP
    field_simp [hd.ne', hAg.ne', Real.pi_ne_zero]
  have hAwin : Real.pi * (t : ℝ) / δ < A_g := hLarge
  have huδ : u ≤ δ := by
    rw [huEq]
    apply (div_le_iff₀ hAg).mpr
    exact ((div_lt_iff₀ hδ).mp hAwin).le.trans_eq (mul_comm _ _)
  exact (not_lt_of_ge (hInf.trans (ENNReal.ofReal_le_ofReal huδ))) hX

include Cuts in
/-- The original vanishing geodesic infimum for arbitrary cofinal genera. -/
theorem source_supercritical_geodesic_cheeger_tendsto_zero_arbitrary_genus
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      {X | ENNReal.ofReal δ < commonBoundaryCheegerInf A X}) atTop (𝓝 0) := by
  obtain ⟨hgs, hfast, M, hM, hbound⟩ := hRegime
  exact supercritical_genus_reindex
    (fun g n => wpProbability G g n {X | ENNReal.ofReal δ < commonBoundaryCheegerInf A X}) 0
    (fun n hn M hM hDensity => source_supercritical_geodesic_cheeger_tendsto_zero_in_probability
      A T AC Cuts C MI RG n hn M hM hDensity δ hδ)
    gs ns hgs hfast M hM hbound

include Cuts in
/-- The original geodesic Cheeger minimum has the first physical score's
survival law in the exact §17 scaling. The inclusive cutoff includes the
zero threshold and works directly with the extended-real infimum. -/
theorem source_supercritical_geodesic_cheeger_survival
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g)
    (t : ℝ≥0) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ENNReal.ofReal (Real.pi * (t : ℝ) / supercriticalScale P g (n g)) <
        commonBoundaryCheegerInf A X}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-((t : ℝ) ^ 2))))) := by
  let μ := fun g => wpProbability G g (n g)
  let geom (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | ENNReal.ofReal (Real.pi * (t : ℝ) / supercriticalScale P g (n g)) <
      commonBoundaryCheegerInf A X}
  let score (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) = 0}
  let limit := Real.exp (-((t : ℝ) ^ 2))
  have hScore : Tendsto (fun g => (μ g).real (score g)) atTop (𝓝 limit) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
      (score_point_void_probability T C MI n hn M hM hDensity t)
    simpa only [μ, score, limit, measureReal_def, Function.comp_def,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hGeom : Tendsto (fun g => (μ g).real (geom g)) atTop (𝓝 limit) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he : 0 < ε / 4 := by positivity
    let W := 2 * (t : ℝ) + 1
    have hW : 0 < W := by unfold W; positivity
    have hπ : 0 < 2 * Real.pi := by positivity
    obtain ⟨E, _, hE⟩ := original_supercritical_ratio_window_iff_cap_score A T AC Cuts MI RG
      n hn M hM hDensity W (ε / 4) hW he
    obtain ⟨K₀, _, F, _, hF⟩ := original_supercritical_bounded_ratio_window_waist_attainment
      A T AC Cuts MI RG n hn M hM hDensity (W / (2 * Real.pi)) (ε / 4) (div_pos hW hπ) he
    filter_upwards [hE, hF, (Metric.tendsto_nhds.mp hScore) (ε / 2) (half_pos hε),
      scale_comparison (P := P) n hn, eventually_ge_atTop 1, WP.Spectral.fast_cusps_eventually_two n hn]
      with g hEg hFg hScoreGood hScale hg hk
    let _ := wpProbability_isFinite G g (n g)
    let a := supercriticalScale P g (n g)
    let d := Real.sqrt (primitivePlanarEffectiveScale g (n g))
    let s := denseS P g (n g)
    let r := (physicalP * s / a) * (t : ℝ)
    let u := Real.pi * (t : ℝ) / a
    have hp := dense_parameters_positive P g (n g) hg hk
    have hd : 0 < d := Real.sqrt_pos.mpr hp.2.2.1
    have hs : 0 < s := hp.2.2.2.2
    have hDS : d ≤ s := Real.sqrt_le_sqrt (le_mul_of_one_le_right hp.2.2.1.le
      (areaMoment_two_ge_one P _ ⟨hp.1.1.le, hp.1.2⟩))
    have hP : 0 < physicalP := by unfold physicalP; positivity
    have ha : 0 < a := mul_pos hP (Real.sqrt_pos.mpr
      (mul_pos (pantsScale_positive g (n g) hg hk) hp.2.2.2.1))
    have hr₀ : 0 ≤ r := mul_nonneg (div_nonneg (mul_nonneg hP.le hs.le) ha.le) t.property
    have hrW : r ≤ W := (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ ha).mpr hScale.2) t.property).trans (le_add_of_nonneg_right (by norm_num))
    have hu₀ : 0 ≤ u := div_nonneg (mul_nonneg Real.pi_pos.le t.property) ha.le
    have huR : r / (2 * Real.pi * s) = u := by
      unfold r u physicalP
      field_simp [hs.ne', ha.ne', Real.pi_ne_zero]
    have huW : u ≤ (W / (2 * Real.pi)) / d := by
      rw [← huR, div_mul_eq_div_div]
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hrW hπ.le) hs.le).trans
        (div_le_div_of_nonneg_left (div_nonneg hW.le hπ.le) hd hDS)
    have hSame : ∀ X ∉ E g ∪ F g, X ∈ geom g ↔ X ∈ score g := by
      intro X hX
      have hCut : X ∈ physicalCommonBoundaryRatioEvent A g (n g) u ↔
          0 < (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) := by
        have h := hEg.2 X (fun hx => hX (Or.inl hx)) r ⟨hr₀, hrW⟩
        have hScoreEq := supercritical_score_prefix_eq_capCount H hg hk X t
        change _ = capScoreCount H X r univ at hScoreEq
        rw [huR, ← hScoreEq] at h
        exact h
      have hAttain : commonBoundaryCheegerInf A X ≤ ENNReal.ofReal u ↔
          X ∈ physicalCommonBoundaryRatioEvent A g (n g) u := by
        constructor
        · intro hInf
          obtain ⟨γ, S, _, _, _, hMin, hCurves⟩ := hFg.2 X (fun hx => hX (Or.inr hx))
            (hInf.trans (ENNReal.ofReal_le_ofReal huW))
          rw [hMin] at hInf
          have hRate := (ENNReal.ofReal_le_ofReal_iff hu₀).mp hInf
          obtain ⟨r, hr, f, hi, hsimple, hdisj, hCommon, hLength⟩ := hCurves
          exact ⟨r, hr, f, hi, hsimple, hdisj, hCommon, fun c =>
            (hLength c).trans (mul_le_mul_of_nonneg_right hRate ENNReal.toReal_nonneg)⟩
        · intro h
          exact iInf_le (fun v : {x : ℝ // 0 ≤ x ∧ X ∈ physicalCommonBoundaryRatioEvent A g (n g) x} =>
            ENNReal.ofReal v.val) ⟨u, hu₀, h⟩
      change ENNReal.ofReal u < commonBoundaryCheegerInf A X ↔
        (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) = 0
      rw [← not_le, hAttain, hCut]
      omega
    have hMeasure : (μ g).real (E g ∪ F g) ≤ ε / 2 := by
      exact (measureReal_union_le _ _).trans (by linarith only [hEg.1, hFg.1])
    have hBound (S T : Set (G.Moduli g (n g) (fun _ => 0))) (hST : S ⊆ T ∪ (E g ∪ F g)) :
        (μ g).real S ≤ (μ g).real T + ε / 2 :=
      (measureReal_mono hST).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hMeasure))
    have h₁ : (μ g).real (geom g) ≤ (μ g).real (score g) + ε / 2 := hBound _ _ (by
      intro X hx
      by_cases hBad : X ∈ E g ∪ F g
      · exact Or.inr hBad
      · exact Or.inl ((hSame X hBad).mp hx))
    have h₂ : (μ g).real (score g) ≤ (μ g).real (geom g) + ε / 2 := hBound _ _ (by
      intro X hx
      by_cases hBad : X ∈ E g ∪ F g
      · exact Or.inr hBad
      · exact Or.inl ((hSame X hBad).mpr hx))
    have hDist : dist ((μ g).real (geom g)) ((μ g).real (score g)) ≤ ε / 2 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [h₂], by linarith only [h₁]⟩
    exact (dist_triangle _ _ _).trans_lt (by linarith only [hDist, hScoreGood])
  apply ((ENNReal.continuous_ofReal.tendsto limit).comp hGeom).congr'
  refine Eventually.of_forall (fun g => ?_)
  let _ := wpProbability_isFinite G g (n g)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

include Cuts in
/-- The same first-point law along any cofinal original genus sequence. -/
theorem source_supercritical_geodesic_cheeger_survival_arbitrary_genus
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) (t : ℝ≥0) :
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      {X | ENNReal.ofReal (Real.pi * (t : ℝ) / supercriticalScale P (gs i) (ns i)) <
        commonBoundaryCheegerInf A X}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-((t : ℝ) ^ 2))))) := by
  obtain ⟨hgs, hfast, M, hM, hbound⟩ := hRegime
  exact supercritical_genus_reindex
    (fun g n => wpProbability G g n {X | ENNReal.ofReal (Real.pi * (t : ℝ) / supercriticalScale P g n) <
      commonBoundaryCheegerInf A X}) (ENNReal.ofReal (Real.exp (-((t : ℝ) ^ 2))))
    (fun n hn M hM hDensity => source_supercritical_geodesic_cheeger_survival
      A T AC Cuts C MI RG n hn M hM hDensity t)
    gs ns hgs hfast M hM hbound

include Cuts in
/-- The survival law for the original two-component geodesic Cheeger
infimum, allowing loop-decorated presentations before the comparison. -/
theorem source_supercritical_two_connected_cheeger_survival
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) (t : ℝ≥0) :
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      {X | ENNReal.ofReal (Real.pi * (t : ℝ) / supercriticalScale P (gs i) (ns i)) <
        twoConnectedGeodesicCheegerInf A X}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-((t : ℝ) ^ 2))))) := by
  simpa only [twoConnectedGeodesicCheegerInf_eq_commonBoundary A T AC Cuts RG] using
    source_supercritical_geodesic_cheeger_survival_arbitrary_genus A T AC Cuts C MI RG gs ns hRegime t

end WP.V5.Stage1.SupercriticalActualRates
