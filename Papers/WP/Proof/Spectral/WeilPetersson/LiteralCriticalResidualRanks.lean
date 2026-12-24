import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalOrdered
import Papers.WP.Proof.Spectral.CriticalMatching.UniformCuspidalExclusion.Source

/-! The first fixed critical spectral ranks lie in a common residual window. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry
open WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.UniformCuspidalExclusion
open scoped ENNReal _root_.Topology

private def residualRankThreshold (m : ℕ) : ℝ :=
  1/4-1/((m:ℝ)+8)

private theorem residualRankThreshold_bounds (m : ℕ) :
    0 < residualRankThreshold m ∧ residualRankThreshold m < 1/4 := by
  have hm : (8:ℝ) ≤ (m:ℝ)+8 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have h : 1/((m:ℝ)+8) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) hm
  unfold residualRankThreshold
  exact ⟨by linarith,sub_lt_self _ (by positivity)⟩

private def residualRankCutoff (m : ℕ) (s : ℝ) : ℝ :=
  min 1 (max 0 (((m:ℝ)+8)*(1/4-s)-1))

private theorem residualRankCutoff_bounds (m : ℕ) (s : ℝ) :
    0 ≤ residualRankCutoff m s ∧ residualRankCutoff m s ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

private def residualRankTest (m : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨residualRankCutoff m,by unfold residualRankCutoff; fun_prop⟩ 1
    (by
      intro s t
      rw [Real.dist_eq]
      change |residualRankCutoff m s-residualRankCutoff m t| ≤ 1
      rw [abs_le]
      have hs := residualRankCutoff_bounds m s
      have ht := residualRankCutoff_bounds m t
      constructor <;> linarith [hs.1,hs.2,ht.1,ht.2])

private theorem residualRankCutoff_zero (m : ℕ) (s : ℝ) (hs : residualRankThreshold m < s) :
    residualRankCutoff m s = 0 := by
  have hp : 0 < (m:ℝ)+8 := by positivity
  have h := (le_div_iff₀ hp).mp (show 1/4-s ≤ 1/((m:ℝ)+8) by
    unfold residualRankThreshold at hs
    linarith)
  unfold residualRankCutoff
  rw [max_eq_left (show ((m:ℝ)+8)*(1/4-s)-1 ≤ 0 by linarith),min_eq_right zero_le_one]

private theorem residual_rank_some_threshold {Ω : ℕ → Type u} [∀ i, MeasurableSpace (Ω i)]
    {E : Type v} [MeasurableSpace E] (μ : ∀ i, Measure (Ω i)) (Y : ∀ i, Ω i → ℝ)
    (Q : Measure E) [IsProbabilityMeasure Q] (Z : E → ℝ)
    (hProb : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i))
    (hMeas : ∀ i, Measurable (Y i)) (hZ : Measurable Z)
    (hPresent : ∀ᵐ ξ ∂Q, Z ξ < 1/4) (hLaw : LawConverges μ Y Q Z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ᶠ i in atTop, μ i {X | residualRankThreshold m < Y i X} ≤ ENNReal.ofReal δ := by
  have hIntTest : Tendsto (fun m => ∫ ξ, residualRankTest m (Z ξ) ∂Q) atTop (𝓝 1) := by
    rw [show (1:ℝ)=(∫ _ξ : E, (1:ℝ) ∂Q) by simp]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro m
      exact ((residualRankTest m).continuous.measurable.comp hZ).aestronglyMeasurable
    · exact integrable_const 1
    · intro m
      apply Eventually.of_forall
      intro ξ
      change ‖residualRankCutoff m (Z ξ)‖ ≤ 1
      have h := residualRankCutoff_bounds m (Z ξ)
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2
    · filter_upwards [hPresent] with ξ hξ
      have hSize : Tendsto (fun m : ℕ => (m:ℝ)+8) atTop atTop :=
        tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
      apply tendsto_const_nhds.congr'
      filter_upwards [hSize.eventually_ge_atTop (2/(1/4-Z ξ))] with m hm
      have hb := (div_le_iff₀ (sub_pos.mpr hξ)).mp hm
      change (1:ℝ) = min 1 (max 0 (((m:ℝ)+8)*(1/4-Z ξ)-1))
      rw [min_eq_left ((show (1:ℝ) ≤ ((m:ℝ)+8)*(1/4-Z ξ)-1 by linarith).trans
        (le_max_right _ _))]
  obtain ⟨m,hm⟩ := (hIntTest.eventually (lt_mem_nhds (sub_lt_self _ hδ))).exists
  refine ⟨m,?_⟩
  filter_upwards [(hLaw (residualRankTest m)).eventually (lt_mem_nhds hm),hProb] with i hi hp
  let := hp
  let B := {X | residualRankThreshold m < Y i X}
  let f := fun X => residualRankTest m (Y i X)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hMeas i)
  have hI : Integrable f (μ i) := (integrable_const (1:ℝ)).mono'
    ((residualRankTest m).continuous.measurable.comp (hMeas i)).aestronglyMeasurable
    (Eventually.of_forall fun X => by
      change ‖residualRankCutoff m (Y i X)‖ ≤ 1
      have h := residualRankCutoff_bounds m (Y i X)
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2)
  have hDom (X : Ω i) : B.indicator (1 : Ω i → ℝ) X ≤ 1-f X := by
    by_cases hX : X ∈ B
    · have h₀ : f X = 0 := residualRankCutoff_zero m (Y i X) hX
      simp [hX,h₀]
    · rw [Set.indicator_of_notMem hX]
      exact sub_nonneg.mpr (residualRankCutoff_bounds m (Y i X)).2
  have hMass : (μ i).real B ≤ 1-∫ X, f X ∂μ i := by
    rw [←integral_indicator_one hB]
    calc
      _ ≤ ∫ X, (1:ℝ)-f X ∂μ i :=
        integral_mono ((integrable_const (1:ℝ)).indicator hB) ((integrable_const 1).sub hI) hDom
      _ = _ := by
        rw [integral_sub (integrable_const 1) hI,integral_const,measureReal_def,
          measure_univ,ENNReal.toReal_one,one_smul]
  rw [←ENNReal.ofReal_toReal (measure_ne_top (μ i) B)]
  exact ENNReal.ofReal_le_ofReal (hMass.trans (by
    change 1-δ < ∫ X, f X ∂μ i at hi
    linarith))

/-- A measurable high-probability event on the original critical WP family
contains the first fixed positive ranks in a common residual window.
Every whole eigenspace in that window is the actual residual eigenspace. -/
theorem original_critical_initial_ranks_are_residual
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (R : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S) (b : HuangBump)
    (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (gs ns : ℕ → ℕ)
    (c : ℝ) (hc : 0 < c) (hgs : Tendsto gs atTop atTop)
    (hn : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c)) (j : ℕ) :
    let hGraph := closed_source_graph_certificates W
    ∃ E : ∀ i, Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (𝓝 1) ∧
      ∀ i X, X ∈ E i →
        ∃ (hs : WP.Stable (gs i) (ns i)) (t : ActualOperator.LowEnergy),
          originalCriticalEnergy S X j ≤ t.val ∧
          (∀ k ≤ j, ∃ ell, S.positiveEigenvalue X (k+1) = some ell ∧ ell ≤ t.val) ∧
          sourceCuspWindow W hGraph (gs i) (ns i) t.val X = 0 ∧
          ∀ e : ActualOperator.LowEnergy, 0 < e.val → e.val ≤ t.val →
            eigenspace (ActualOperator.laplacian (sourceLift W (gs i) (ns i) hs X).group
              (hGraph (gs i) (ns i) hs X)) e.val =
            Cusps.residualEigenspace ((literalCuspData W hGraph).atlas (gs i) (ns i) hs X)
              (hGraph (gs i) (ns i) hs X) e.val := by
  classical
  let hGraph := closed_source_graph_certificates W
  let μ (i : ℕ) := wpProbability G (gs i) (ns i)
  let Ξ (i : ℕ) := sourceActualPoint W hGraph R (gs i) (ns i)
  let Y (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) := orderedCriticalEnergy (Ξ i X) j
  let U (i m : ℕ) := sourceCuspWindow W hGraph (gs i) (ns i) (residualRankThreshold m)
  have hStable : ∀ᶠ i in atTop, WP.Stable (gs i) (ns i) :=
    (hgs.eventually (eventually_ge_atTop (2:ℕ))).mono fun i hi => by unfold WP.Stable; omega
  have hProb : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i) :=
    hStable.mono fun i hs => wpProbability_isProbabilityMeasure G (gs i) (ns i) hs
      (R.uniformRegularity.1 (gs i) (ns i) hs)
  have hY (i : ℕ) : Measurable (Y i) :=
    (continuous_orderedCriticalEnergy j).measurable.comp (sourceActualPoint_measurable W hGraph R (gs i) (ns i))
  obtain ⟨hE, _, _, _, hν, Q, _hQ, hAll, hLaw, _hGap⟩ :=
    source_arbitrary_genus_actual_count_matching_and_spectrum
      G H A B W D R S RH b T AC Cuts MI RG gs ns c hc hgs hn
  let := hν
  have hRanks := lawConverges_continuous_map _ _ _ _ hLaw _
    (continuous_orderedCriticalEnergy j)
  have hPresent := orderedCriticalEnergy_ae_present c hc hE Q hAll j
  have hUniform := source_uniform_actual_cuspidal_exclusion G H A B W D hGraph R S RH b
    SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics FunnelLongWaist.literalFunnelFamily
    T AC Cuts MI hE
  have hEnv : ∀ᶠ i in atTop, 1 ≤ ns i ∧ (ns i:ℝ) ≤ (c+1)*Real.sqrt (gs i:ℝ) :=
    ((sequence_cusps_positive gs ns c hc hn).and
      (sequence_cusp_envelope gs ns c (c+1) hgs hn (by linarith))).mono
        (fun _ h => ⟨h.1, (le_add_of_nonneg_right (by norm_num)).trans h.2⟩)
  let Good (i m : ℕ) := {X | Y i X ≤ residualRankThreshold m ∧ U i m X = 0}
  let E (i : ℕ) := if WP.Stable (gs i) (ns i) then ⋃ m, Good i m else ∅
  have hMeas (i : ℕ) : MeasurableSet (E i) := by
    classical
    by_cases hi : WP.Stable (gs i) (ns i)
    · simp only [E,ite_eq_left hi]
      exact MeasurableSet.iUnion (fun m => (measurableSet_le (hY i) measurable_const).inter
        (measurableSet_eq_fun
          (sourceCuspWindow_measurable W hGraph R (gs i) (ns i) _ (residualRankThreshold_bounds m).2)
          measurable_const))
    · simp [E,hi]
  have hBad : Tendsto (fun i => μ i (E i)ᶜ) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    by_cases hTop : ε = ∞
    · exact Eventually.of_forall (fun _ => hTop ▸ le_top)
    let δ := ε.toReal/2
    have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' hTop) (by norm_num)
    obtain ⟨m,hm⟩ := residual_rank_some_threshold μ Y Q (fun ξ => orderedCriticalEnergy ξ j)
      hProb hY (continuous_orderedCriticalEnergy j).measurable hPresent hRanks δ hδ
    have hCuspidal := (source_uniform_closed_cuspidal_window_along_sequences W hGraph R hUniform
      gs ns hgs (c+1) (by positivity) hEnv (residualRankThreshold m)
      (residualRankThreshold_bounds m).1 (residualRankThreshold_bounds m).2).2
    filter_upwards [hm,hStable,hCuspidal.eventually_le_const
      (ENNReal.ofReal_pos.mpr hδ)] with i hi hs hC
    let Tail := {X | residualRankThreshold m < Y i X}
    let Cusp := {X | U i m X ≠ 0}
    have hSub : (E i)ᶜ ⊆ Tail ∪ Cusp := by
      intro X hX
      by_contra h
      have hP : Y i X ≤ residualRankThreshold m ∧ U i m X = 0 :=
        ⟨not_lt.mp (not_or.mp h).1,not_not.mp (not_or.mp h).2⟩
      exact hX (by simpa only [E,ite_eq_left hs] using (mem_iUnion.mpr ⟨m,hP⟩ :
        X ∈ ⋃ m, Good i m))
    refine ((measure_mono hSub).trans (measure_union_le _ _)).trans ?_
    refine (add_le_add hi hC).trans_eq ?_
    rw [←ENNReal.ofReal_add hδ.le hδ.le,
      show δ+δ=ε.toReal by dsimp only [δ]; ring,ENNReal.ofReal_toReal hTop]
  refine ⟨E,hMeas,?_,?_⟩
  · have ht := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto (0:ℝ≥0∞)).comp hBad
    simp only [tsub_zero] at ht
    apply ht.congr'
    filter_upwards [hProb] with i hi
    let := hi
    change 1-μ i (E i)ᶜ = μ i (E i)
    rw [←measure_univ (μ := μ i),←measure_compl (hMeas i).compl (measure_ne_top _ _),compl_compl]
  · intro i X hX
    by_cases hs : WP.Stable (gs i) (ns i)
    · simp only [E,ite_eq_left hs,mem_iUnion] at hX
      obtain ⟨m,hm⟩ := hX
      let t : ActualOperator.LowEnergy := ⟨residualRankThreshold m,(residualRankThreshold_bounds m).1.le,
        (residualRankThreshold_bounds m).2⟩
      change Y i X ≤ t.val ∧ U i m X = 0 at hm
      have hP : originalCriticalEnergy S X j ≤ t.val := by
        have he := source_orderedCriticalEnergy_eq_original A B W hGraph R S RH hs X j
        change Y i X = originalCriticalEnergy S X j at he
        rw [←he]
        exact hm.1
      have hzero : sourceCuspWindow W hGraph (gs i) (ns i) t.val X = 0 := hm.2
      refine ⟨hs,t,hP,?_,hzero,source_cusp_window_zero_means_full_residual W hGraph R hs X _ hzero⟩
      obtain ⟨ell,hj,hlt⟩ := (originalCriticalEnergy_present S X j).mp (hP.trans_lt t.property.2)
      unfold originalCriticalEnergy at hP
      rw [hj,Option.getD_some,min_eq_left hlt.le] at hP
      intro k hk
      obtain ⟨a,ha⟩ := S.initial_segment X (k+1) (j+1) ell (by omega) (by omega) hj
      exact ⟨a,ha,(S.ordered X (k+1) (j+1) a ell (by omega) (by omega) ha hj).trans hP⟩
    · simp [E,hs] at hX

end WP.V5.Task2.CriticalMoving.Wrappers
