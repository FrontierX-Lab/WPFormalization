import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingLocalizedPrefix

/-! Simultaneous localization on the actual WP probability space. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w t

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.SharpCountMatching
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.HeckeScalarProof WP.V5.Critical.DisjointPants
open WP.Geometry.HyperbolicModel WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped ENNReal UpperHalfPlane MatrixGroups _root_.Topology BigOperators Classical

private theorem moving_localization_tail_bounds
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : AmbientRealization H} {hc : CompleteAmbient A} {B : SourceBundle A hc}
    {W : ClassicalWPSource B} (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ) (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (hLaw : LawConverges (fun g => wpProbability G g (n g))
      (fun g => movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id ∧
      ∀ a : ℝ, 0<a → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
        (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val}
        ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))))
    (j : ℕ) (η : ℝ) (hη : 0<η) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧ ∀ᶠ g in atTop,
      (wpProbability G g (n g)).real {X | (movingSourceDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a≤x.val} < (j:ℝ≥0∞)} < η ∧
      (wpProbability G g (n g)).real {X | (movingSourceDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | b≤x.val} ≠ 0} < η := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let Ξ (g : ℕ) := movingSourceDeficitPoint hG Q g (n g)
  let (g : ℕ) : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
  let κ := edgeIntensityConstant
  have hκ : 0<κ := by unfold κ edgeIntensityConstant; positivity
  obtain ⟨r,hr,hPo⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((finite_poisson_lower_tail_tendsto_zero j).eventually_lt_const hη)).exists
  let a := κ/r
  have ha : 0<a := div_pos hκ hr
  let b := max (a+1) (κ/η+1)
  have hab : a<b := (lt_add_one a).trans_le (le_max_left _ _)
  have hb := ha.trans hab
  have hRate : κ/b < η := by
    have hB : κ/η < b := (lt_add_one _).trans_le (le_max_right _ _)
    apply (div_lt_iff₀ hb).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hη).mp hB
  let Tail (c : ℝ) (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    (Ξ g X).toMeasure {x | c≤x.val}
  let U (g : ℕ) := {X | Tail b g X ≠ 0}
  have hN := wp_actual_moving_edge_lower_tail_probability hG Q n hPos j a ha
    (wp_actual_moving_edge_joint_closed_tail_counts hG Q n hLaw 1 (fun _=>a) (fun _=>ha))
  rw [show edgeIntensityConstant/a=r from div_div_cancel₀ hκ.ne'] at hN
  have hN' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hN
  have hPoPos : 0≤Real.exp (-r)*∑ k ∈ Finset.range j,r^k/(k.factorial:ℝ) := by positivity
  rw [ENNReal.toReal_ofReal hPoPos] at hN'
  have hBorel : MeasurableSet {x : EdgeDeficit | b≤x.val} := measurableSet_le measurable_const measurable_subtype_coe
  have hU := (hLaw.2 b hb).eventually_lt_const
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hRate)
  refine ⟨a,b,ha,hab,?_⟩
  filter_upwards [hN'.eventually_lt_const hPo,hU,hPos,eventually_ge_atTop (2:ℕ)] with g hSmall hMean hp hg
  have hSt : WP.Stable g (n g) := by unfold WP.Stable; omega
  let t₀ := 1/4-a*(cuspScale g (n g))^2
  have ht : t₀<1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hp))
  have hEq : {X | Tail a g X < (j:ℝ≥0∞)} = {X | movingSourcePrefixCount hG Q g (n g) a X < j} := by
    ext X
    change Tail a g X < (j:ℝ≥0∞) ↔ movingSourcePrefixCount hG Q g (n g) a X<j
    rw [movingSourcePrefixCount,dite_eq_left ht,←Nat.cast_lt (α:=ℝ≥0∞),
      sourcePositiveCountNat_cast W hG Q g (n g) t₀ ht X]
    rw [show Tail a g X=sourcePositiveCount W hG Q g (n g) t₀ X from
      movingSourceDeficitPoint_upper_tail hG Q g (n g) hSt hp a X]
  constructor
  · change (μ g).real {X | Tail a g X < (j:ℝ≥0∞)} < η
    rw [hEq]
    exact hSmall
  · have hMeas : Measurable (Tail b g) := (pointMeasure_borel_eval_measurable hBorel).comp
      (movingSourceDeficitPoint_measurable hG Q g (n g))
    have hEvent : U g = {X | 1≤Tail b g X} := by
      ext X
      constructor
      · intro hne
        obtain ⟨x,hx,hAtom⟩ := pointMeasure_exists_atom_of_measure_ne_zero (Ξ g X) hne
        exact (pointMeasure_one_le_singleton _ hAtom).trans (measure_mono (singleton_subset_iff.mpr hx))
      · intro hq hz
        exact (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞)<1)) (hz ▸ hq)
    have hm := mul_meas_ge_le_lintegral (μ := μ g) hMeas 1
    rw [one_mul,←hEvent] at hm
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
      (hm.trans_lt hMean)).trans_eq (ENNReal.toReal_ofReal hη.le)

/-- The actual K.17 embedded neighborhoods obey one deterministic subpower bound
on the original sampled surfaces. -/
def movingLocalizedAreaBound (n : ℕ → ℕ) (g : ℕ) : ℝ :=
  2*Real.pi+Real.log g*Real.sinh (edgeGoodRadius g (cuspScale g (n g)))

/-- With probability tending to one, an actual initial positive spectral
prefix contains the first `j` modes and has simple eigenfunctions close
to the jointly embedded native K.17 trials on that same WP sample. -/
theorem wp_moving_actual_localized_prefix_of_original_catalogue
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,t} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (hBump : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (j : ℕ) (ε : ℝ) (hε : 0<ε) :
    (∀ δ : ℝ, 0<δ → ∀ᶠ g in atTop, movingLocalizedAreaBound n g ≤ (g:ℝ)^δ) ∧
    Tendsto (fun g => (wpProbability G g (n g)).real {X |
      ¬OriginalMovingLocalizedPrefix (T:=T) (AC:=AC) hG g (n g) X j ε (movingLocalizedAreaBound n g)})
      atTop (𝓝 0) := by
  refine ⟨fun δ hδ => (moving_original_K17_neighborhood_area_subpower n hc hclog δ hδ).mono
    (fun g hg => hg (Real.log g) le_rfl),?_⟩
  let μ (g : ℕ) := wpProbability G g (n g)
  let Ξ (g : ℕ) := movingSourceDeficitPoint hG Q g (n g)
  let c (g : ℕ) := cuspScale g (n g)
  let (g : ℕ) : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
  have hLaw := wp_moving_actual_vague_and_tail_means_of_original_catalogue A B W D T AC Cuts RG MI FF
    hs03 hG Q S R hBump FS BG J PC n hc hclog
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hμ : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  apply tendsto_order.mpr
  refine ⟨fun x hx => Eventually.of_forall (fun _ => hx.trans_le measureReal_nonneg),fun η hη => ?_⟩
  let ζ := η/6
  have hζ : 0<ζ := div_pos hη (by norm_num)
  obtain ⟨a,b,ha,hab,hTails⟩ := moving_localization_tail_bounds hG Q n hPos hLaw j ζ hζ
  obtain ⟨d,s,ρ,hs,hFirst,hLast,hρ,hρa,hWidth,hBins⟩ := moving_edge_exists_small_mesh_isolated_bins μ Ξ hμ
    (fun g => movingSourceDeficitPoint_measurable hG Q g (n g)) hLaw.1 a b ε ζ ha hab hε hζ
  let a₀ := a/2
  have ha₀ : 0<a₀ := div_pos ha (by norm_num)
  have hStart (i : Fin (d+1)) : a₀ ≤ s i-ρ := by
    have h := hs.monotone (Fin.zero_le i)
    rw [hFirst] at h
    change a/2 ≤ s i-ρ
    linarith only [h,hρa]
  let f (i : Fin (d+1) × Fin 3) := if i.2=0 then s i.1 else if i.2=1 then s i.1-ρ else s i.1+ρ
  let e := Fintype.equivFin (Fin (d+1) × Fin 3)
  let p := f ∘ e.symm
  have hp (i : Fin (Fintype.card (Fin (d+1) × Fin 3))) : 0 < p i := by
    have h : 0 < s (e.symm i).1-ρ := ha₀.trans_le (hStart (e.symm i).1)
    have hsP : 0 < s (e.symm i).1 := by linarith only [h,hρ]
    dsimp only [p,Function.comp_apply,f]
    split
    · exact hsP
    · split
      · exact h
      · exact add_pos hsP hρ
  have hL1 := wp_moving_joint_prefix_mismatch_tendsto_zero hG Q n hPos _ p hp
    (fun i => by
      have hI := (actual_source_moving_count_mean G H A B W D hG Q S R hBump FS BG J PC
        n hc hPos hLog (p i) (hp i)).1
      have hJ := moving_edge_full_model_count_eventually_integrable T MI n hc hPos hLog (p i) (hp i)
      exact (hI.and hJ).mono (fun _ h => (h.1.sub h.2).abs))
    (fun i => wp_moving_count_L1_of_original_catalogue B W D AC Cuts RG MI FF hs03 hG Q S R hBump
      FS BG J PC n hc hclog (p i) (hp i))
  let M (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) := {X |
    (fun i => movingSourcePrefixCount hG Q g (n g) (p i) X) ≠
        (fun i => pantsEnergyCount H X (1/4-(p i)*(c g)^2))}
  let L (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) := {X |
    (Ξ g X).toMeasure {x : EdgeDeficit | a≤x.val} < (j:ℝ≥0∞)}
  let U (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) := {X |
    (Ξ g X).toMeasure {x : EdgeDeficit | b≤x.val} ≠ 0}
  let F (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) := {X | movingEdgeBinMarginBad s ρ (Ξ g X)}
  obtain ⟨E,hE,hGeometry⟩ := wp_moving_original_good_event_of_discard AC Cuts W n hc hclog a₀ a₀ ha₀ ha₀
    (wp_moving_original_good_threshold_discard AC Cuts RG MI n W hc hclog a₀ ha₀)
  have hEm : Tendsto (fun g => (μ g).real (E g)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,measureReal_def] using
      (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hE
  have hRadius := (moving_original_K17_bin_error_tendsto_zero n hclog a₀ ρ ha₀).eventually_lt_const
    (lt_min (by norm_num : (0:ℝ)<1/4) (by positivity : (0:ℝ)<ε/8))
  have hWaist := moving_waist_cutoff_le_log_eventually n hc hPos hLog a ha
  have hSmall : ∀ᶠ g in atTop, b*c g^2 < 1/4 := by
    have h := (hc.pow 2).const_mul b
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hTails,hBins,hL1.eventually_lt_const hζ,hEm.eventually_lt_const hζ,
    hGeometry,hRadius,hWaist,hSmall,hPos,eventually_ge_atTop (2:ℕ)]
    with g hT hF hM hE hGeometry hRadius hWaist hSmall hCp hGen
  have hsG : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hCutPos : 0<1/4-s (Fin.last d)*(c g)^2 := by rw [hLast]; exact sub_pos.mpr hSmall
  have hSmallA : a*c g^2 < 1/4 := (mul_le_mul_of_nonneg_right hab.le (sq_nonneg _)).trans_lt hSmall
  have hSub : {X | ¬OriginalMovingLocalizedPrefix (T:=T) (AC:=AC) hG g (n g) X j ε
      (movingLocalizedAreaBound n g)} ⊆ (((L g ∪ U g) ∪ F g) ∪ M g) ∪ E g := by
    intro X hX
    by_contra hOut
    have hAll : X∉L g ∧ X∉U g ∧ X∉F g ∧ X∉M g ∧ X∉E g := by
      simpa only [mem_union,not_or,and_assoc] using hOut
    apply hX
    have hCounts := not_not.mp hAll.2.2.2.1
    have hMatch (i : Fin (d+1)) (x : ℝ) (hx : x=s i ∨ x=s i-ρ ∨ x=s i+ρ) :
        movingSourcePrefixCount hG Q g (n g) x X = pantsEnergyCount H X (1/4-x*(c g)^2) := by
      have hVal (k : Fin 3) := congrFun hCounts (e (i,k))
      change ∀ k : Fin 3, movingSourcePrefixCount hG Q g (n g) (p (e (i,k))) X =
        pantsEnergyCount H X (1/4-p (e (i,k))*(c g)^2) at hVal
      simp only [p,Function.comp_apply,Equiv.symm_apply_apply,f] at hVal
      rcases hx with rfl|rfl|rfl
      · simpa using hVal 0
      · simpa using hVal 1
      · simpa using hVal 2
    have htail : (j:ℝ≥0∞) ≤ (Ξ g X).toMeasure {x | s 0≤x.val} := by
      rw [hFirst]
      exact le_of_not_gt hAll.1
    have hVoid : (Ξ g X).toMeasure {x | s (Fin.last d)≤x.val} = 0 := by
      rw [hLast]
      exact not_not.mp hAll.2.1
    have hGeo := hGeometry hsG X hAll.2.2.2.2
    rw [show a₀+a₀=a by dsimp only [a₀]; ring] at hGeo
    obtain ⟨o,κ,hκ,leaf,hLeaf,hDef,hIso⟩ := hGeo
    have hn : 0<n g := by
      by_contra! hn
      simp [cuspScale,Nat.eq_zero_of_le_zero hn] at hCp
    have hNC := ActualSourceNoncompact.actual_source_cusp_not_compact W g (n g) hsG X hn
    have hArea (i : Fin (pantsEnergyCount H X (1/4-a*(c g)^2))) :
        2*Real.pi+H.length (κ i)*Real.sinh (edgeGoodRadius g (c g)) ≤
          movingLocalizedAreaBound n g := by
      have hw := ((moving_edge_model_energy_iff_cutoff a (c g) ha hCp hSmallA _
        (H.length_pos (κ i)).le).mp (hDef i)).trans hWaist
      have hRad : 0 ≤ edgeGoodRadius g (c g) := add_nonneg
        (add_nonneg (div_nonneg (by positivity) hCp.le) (inv_nonneg.mpr hCp.le)) zero_le_one
      exact add_le_add_right (mul_le_mul_of_nonneg_right hw (Real.sinh_nonneg_iff.mpr hRad)) _
    exact actual_moving_localized_prefix_of_matched_bins Cuts D.slices A.bordered D.native FF hs03
      hG Q hsG (by omega) hCp X hNC s hs.monotone ρ ε a₀ hρ ha₀ hStart (fun i => (hWidth i).le)
      hCutPos hMatch hAll.2.2.1 hVoid j htail
      ⟨by linarith only [lt_of_lt_of_le hRadius (min_le_left _ _)],
        by linarith only [lt_of_lt_of_le hRadius (min_le_right _ _)]⟩ _
      (by rw [hFirst]) o κ hκ leaf hLeaf (by rwa [hFirst]) hArea hIso
  have hBound : (μ g).real {X | ¬OriginalMovingLocalizedPrefix (T:=T) (AC:=AC) hG g (n g) X j ε
      (movingLocalizedAreaBound n g)} ≤ (μ g).real (L g)+(μ g).real (U g)+(μ g).real (F g)+
        (μ g).real (M g)+(μ g).real (E g) := by
    refine (measureReal_mono hSub).trans ?_
    linarith only [measureReal_union_le (μ:=μ g) (L g) (U g),
      measureReal_union_le (μ:=μ g) (L g ∪ U g) (F g),
      measureReal_union_le (μ:=μ g) ((L g ∪ U g) ∪ F g) (M g),
      measureReal_union_le (μ:=μ g) (((L g ∪ U g) ∪ F g) ∪ M g) (E g)]
  change (μ g).real (L g) < ζ ∧ (μ g).real (U g) < ζ at hT
  change (μ g).real (F g)<ζ at hF
  change (μ g).real (M g)<ζ at hM
  linarith only [hBound,hT.1,hT.2,hF,hM,hE,hη,show ζ=η/6 from rfl]

/-- The high-probability localization assertion has measurable good
sets on the same original probability spaces. -/
theorem wp_moving_actual_localized_prefix_measurable_event
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : AmbientRealization H} {T : MulticurveTopology.{u,v,w,t} G H}
    {AC : AmbientCurveCompatibility A T} {B : SourceBundle A AC.complete_domain}
    {W : ClassicalWPSource B} (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ) (j : ℕ) (ε : ℝ)
    (h : Tendsto (fun g => (wpProbability G g (n g)).real {X |
      ¬OriginalMovingLocalizedPrefix (T:=T) (AC:=AC) hG g (n g) X j ε (movingLocalizedAreaBound n g)})
      atTop (𝓝 0)) :
    ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (E g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 1) ∧
      ∀ g X, X ∈ E g →
        OriginalMovingLocalizedPrefix (T:=T) (AC:=AC) hG g (n g) X j ε (movingLocalizedAreaBound n g) := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let (g : ℕ) : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
  let Bad (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) := {X |
    ¬OriginalMovingLocalizedPrefix (T:=T) (AC:=AC) hG g (n g) X j ε (movingLocalizedAreaBound n g)}
  let E (g : ℕ) := (toMeasurable (μ g) (Bad g))ᶜ
  have hBad : Tendsto (fun g => μ g (Bad g)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero]
      using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp h
  have hOne : Tendsto (fun g => 1-μ g (Bad g)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,tsub_zero] using
      ((ENNReal.continuous_sub_left (a:=(1:ℝ≥0∞)) (by simp)).tendsto 0).comp hBad
  refine ⟨E,fun g => (measurableSet_toMeasurable (μ g) (Bad g)).compl,?_,?_⟩
  · apply hOne.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    let : IsProbabilityMeasure (μ g) :=
      wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
    change 1-μ g (Bad g) = μ g (toMeasurable (μ g) (Bad g))ᶜ
    rw [measure_compl (measurableSet_toMeasurable _ _) (measure_ne_top _ _),measure_toMeasurable,measure_univ]
  · intro g X hX
    by_contra hx
    exact hX (subset_toMeasurable _ _ hx)

end WP.V5.Stage1.LiteralCutTransplant
