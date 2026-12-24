import Papers.WP.Proof.Spectral.WeilPetersson.CriticalConditionalWrapper
import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SourceArbitrary
import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SourceArbitraryMean
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps
import Papers.WP.Proof.Spectral.Funnel.Energy.ModelEnergyRange
import Papers.WP.Proof.Spectral.Huang.ModelDistribution.LiteralContour

/-! The complete critical-spectral proof chain with its funnel and closed
WP graphs supplied by the actual quotients. The positive critical density
supplies the eventual cusp condition on the original genus sequence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Task2.CriticalMoving.Wrappers
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral CriticalMeanProof CriticalCountProof
open FunnelLongWaist FunnelEnergyProof NativeFullAssembly
open WP.V5.Stage1.CriticalExceptionalActual WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Stage1.ActualSourceNoncompact
open WP.Probability WP.V5.Stage1.GenusReindex WP.V5.Stage1.ActualEtaMatching
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.SharpCountMatching
open scoped _root_.Topology ENNReal

/-- The scalar model coordinate of the paper is the bottom of the actual
closed Laplacian for the original positive-waist subgroup. -/
theorem critical_waist_energy_eq_closed_bottom (s : Waist) :
    (waistToEnergy actual_model_energy_range s).val = actualFunnelEnergy literalFunnelFamily s :=
  (actual_funnel_spectral_bottom literalFunnelFamily s).symm

/-- The actual closed operator is single valued on every marked WP
surface in the source, with the same lift used for the cusp atlas. -/
theorem closed_source_graph_certificates
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) : SourceGraphCertificates W := by
  intro g n hs X
  exact ActualOperator.closedDifferentialGraph_singleValued (sourceLift W g n hs X).group

/-- Critical total and residual/cuspidal point-process and mean limits,
with the literal closed funnel and the same zeta/exceptional measure
identity in the upstream count comparison. The actual Eisenstein residues
are retained in the full split theorem. -/
theorem literal_critical_exceptional_spectrum
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (R : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (b : HuangBump) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (E : SourceEisensteinFamily W (closed_source_graph_certificates W))
    (hEi : SourceEisensteinIdentification W (closed_source_graph_certificates W) E) :
    let hGraph := closed_source_graph_certificates W
    ∃ hE : ModelEnergyRange,
      Measurable (waistToEnergy hE) ∧
      (∀ s : Waist, (waistToEnergy hE s).val = actualFunnelEnergy literalFunnelFamily s) ∧
      (∀ c : ℝ, 0 < c → ∃ hnu : IsFiniteMeasureOnCompacts (energyIntensity c hE),
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i)),
          CriticalRegime gs ns c →
            JoinedCriticalConclusion (literalSequence W hGraph gs ns hs)
              (sequenceTotalCertificates W hGraph R gs ns hs) (sequenceCuspData W hGraph gs ns hs)
              (sequenceSplitCertificates W hGraph R gs ns hs) c hE hnu) ∧
      UniformCuspidalExclusionTarget B (literalFamily W hGraph) (literalCuspData W hGraph)
        R.uniformRegularity := by
  dsimp only
  refine ⟨actual_model_energy_range, ?_⟩
  obtain ⟨hMeasurable, hcritical, hcuspidal⟩ := source_actual_critical_exceptional_spectrum
    G H A B W D (closed_source_graph_certificates W) R S RH b
    SchulzeExact.literalNormalSourceFamily literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics literalFunnelFamily
    T AC Cuts MI RG actual_model_energy_range E hEi
  refine ⟨hMeasurable, critical_waist_energy_eq_closed_bottom, ?_, hcuspidal⟩
  intro c hc
  obtain ⟨hnu, hlimit⟩ := hcritical c hc
  refine ⟨hnu, ?_⟩
  intro gs ns hs hreg
  apply hlimit gs ns hs hreg
  filter_upwards [sequence_cusps_positive gs ns c hc hreg.2.2] with i hi
  intro X
  exact actual_source_cusp_not_compact W (gs i) (ns i) (hs i) X (by omega)

/-- The original critical matching claim for any genus sequence. The closed
prefix errors, simultaneous integer counts, and Poisson law and mean of the
total spectrum use the same WP source and full spectral multiplicities. -/
theorem source_arbitrary_genus_actual_count_matching_and_spectrum
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (R : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S) (b : HuangBump)
    (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (c : ℝ) (hc : 0 < c) (hgs : Tendsto gs atTop atTop)
    (hn : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c)) :
    let hGraph := closed_source_graph_certificates W
    let μ (i : ℕ) := wpProbability G (gs i) (ns i)
    let N (i : ℕ) := sourcePositiveCount W hGraph R (gs i) (ns i)
    let Ξ (i : ℕ) := sourceActualPoint W hGraph R (gs i) (ns i)
    ∃ hE : ModelEnergyRange,
    (∀ t : ℝ, 0 ≤ t → t < 1/4 →
      (∀ᶠ i in atTop, Integrable (fun X => (N i t X).toReal) (μ i) ∧
        Integrable (fun X => |(N i t X).toReal - (pantsEnergyCount H X t:ℝ)|) (μ i)) ∧
      Tendsto (fun i => ∫ X, |(N i t X).toReal - (pantsEnergyCount H X t:ℝ)| ∂μ i) atTop (𝓝 0)) ∧
    (∀ (d : ℕ) (t : Fin d → ActualOperator.LowEnergy),
      let E (i : ℕ) := {X : G.Moduli (gs i) (ns i) (fun _ => 0) |
        (fun k => sourcePositiveCountNat W hGraph R (gs i) (ns i) (t k).val (t k).property.2 X) ≠
          (fun k => pantsEnergyCount H X (t k).val)}
      (∀ i, MeasurableSet (E i)) ∧ Tendsto (fun i => (μ i).real (E i)) atTop (𝓝 0)) ∧
    MeanVagueLimit ActualOperator.LowEnergy μ Ξ (energyIntensity c hE) ∧
    ∃ hν : IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _ := hν; IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q) ∧
        IsPoissonPointProcessLawAllFinite ActualOperator.LowEnergy (energyIntensity c hE) Q ∧
        LawConverges μ Ξ Q id ∧
        LawConverges μ (fun i => sourceActualGap W hGraph (gs i) (ns i)) Q firstGap := by
  classical
  dsimp only
  let hGraph := closed_source_graph_certificates W
  let hE := actual_model_energy_range
  let F := literalFunnelFamily
  let FS := SchulzeExact.literalNormalSourceFamily
  let BG := literal_core_geodesic_background
  let J := WP.Topology.PlanarJordan.classics
  let PC := WP.Topology.PlanarRegions.classics
  have hZero (g n : ℕ) (t : ℝ) (ht : t ≤ 0) (X : G.Moduli g n (fun _ => 0)) :
      sourcePositiveCount W hGraph R g n t X = 0 := by
    by_cases hs : WP.Stable g n
    · rw [sourcePositiveCount_of_stable W hGraph R g n hs]
      change ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
        {e : ActualOperator.LowEnergy | e.val ≤ t} = 0
      have hMeas : MeasurableSet {e : ActualOperator.LowEnergy | e.val ≤ t} :=
        measurableSet_le measurable_subtype_coe measurable_const
      rw [ActualOperator.lowEnergyMeasure,Measure.sum_apply _ hMeas,ENNReal.tsum_eq_zero]
      intro e
      by_cases he : 0 < e.val
      · have hOut : e ∉ {a : ActualOperator.LowEnergy | a.val ≤ t} :=
          fun h => (not_le_of_gt he) (h.trans ht)
        rw [ite_eq_left he,Measure.smul_apply,Measure.dirac_apply' _ hMeas,Set.indicator_of_notMem hOut,smul_zero]
      · simp [he]
    · simp only [sourcePositiveCount,dite_eq_right hs]
  refine ⟨hE,?_,?_,source_arbitrary_genus_actual_mean_vague G H A B W D hGraph R S RH b
    FS BG J PC F T AC Cuts MI RG hE gs ns c hc hgs hn,?_⟩
  · intro t _ hq
    by_cases ht₀ : t ≤ 0
    · simp only [hZero _ _ _ ht₀,WP.V5.Stage1.PantsEnergy.pantsEnergyCount_nonpositive H _ _ ht₀,
        ENNReal.toReal_zero,Nat.cast_zero,sub_self,abs_zero,integral_zero]
      exact ⟨Eventually.of_forall fun _ => ⟨integrable_zero _ _ _,integrable_zero _ _ _⟩,tendsto_const_nhds⟩
    have hpos : 0 < t := lt_of_not_ge ht₀
    let N (g n : ℕ) := fun X => (sourcePositiveCount W hGraph R g n t X).toReal
    let E (g n : ℕ) := fun X => |N g n X - (pantsEnergyCount H X t:ℝ)|
    let I (g n : ℕ) := Integrable (N g n) (wpProbability G g n) ∧
      Integrable (E g n) (wpProbability G g n)
    have hDiag (m : ℕ → ℕ) (hm : Tendsto (fun g => (m g:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c)) :=
      source_actual_prefix_L1_matching G H A B W D hGraph R S RH b FS BG J PC
        F T AC Cuts MI hE m c hc hm t hpos hq
    have hI := critical_genus_reindex c hc.le (fun g n => if I g n then (0:ℝ) else 1) 0
      (fun m hm => tendsto_const_nhds.congr' ((hDiag m hm).1.mono fun _ h => (ite_eq_left h).symm))
      gs ns hgs hn
    refine ⟨(hI.eventually_lt_const (zero_lt_one' ℝ)).mono ?_,?_⟩
    · intro i hi
      change I (gs i) (ns i)
      change (if I (gs i) (ns i) then (0:ℝ) else 1) < 1 at hi
      by_contra h
      simp only [ite_eq_right h,lt_self_iff_false] at hi
    · exact critical_genus_reindex c hc.le
        (fun g n => ∫ X, E g n X ∂wpProbability G g n) 0
        (fun m hm => (hDiag m hm).2) gs ns hgs hn
  · intro d t
    let E (g n : ℕ) := {X : G.Moduli g n (fun _ => 0) |
      (fun k => sourcePositiveCountNat W hGraph R g n (t k).val (t k).property.2 X) ≠
        (fun k => pantsEnergyCount H X (t k).val)}
    let t' (k : Fin d) : Ioo (0:ℝ) (1/4) :=
      if h : 0 < (t k).val then ⟨(t k).val,h,(t k).property.2⟩ else ⟨1/8,by norm_num⟩
    let E' (g n : ℕ) := {X : G.Moduli g n (fun _ => 0) |
      (fun k => sourcePositiveCountNat W hGraph R g n (t' k).val (t' k).property.2 X) ≠
        (fun k => pantsEnergyCount H X (t' k).val)}
    have hDiag (m : ℕ → ℕ) (hm : Tendsto (fun g => (m g:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c)) :=
      source_actual_finite_prefix_count_matching G H A B W D hGraph R S RH b FS BG J PC
        F T AC Cuts MI hE m c hc hm d t'
    refine ⟨fun i => ?_,?_⟩
    · exact (measurableSet_eq_fun
        (Measurable.of_eval fun k => sourcePositiveCountNat_measurable W hGraph R _ _ (t k).val (t k).property.2)
        (Measurable.of_eval fun k => WP.V5.Stage1.PantsEnergy.pantsEnergyCount_measurable_below_quarter
          H (t k).val (t k).property.2)).compl
    · have hlim := critical_genus_reindex c hc.le
        (fun g n => (wpProbability G g n).real (E' g n)) 0
        (fun m hm => (hDiag m hm).2) gs ns hgs hn
      refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => ?_) hlim
      let g := gs i
      let n := ns i
      let : IsFiniteMeasure (wpProbability G g n) := WP.RandomGeometry.wpProbability_isFinite G g n
      apply measureReal_mono _ (measure_ne_top _ _)
      intro X hX hEq
      apply hX
      funext k
      by_cases hk : 0 < (t k).val
      · simpa only [t',dite_eq_left hk] using congrFun hEq k
      · have ht₀ := le_of_not_gt hk
        have hNat := sourcePositiveCountNat_real W hGraph R g n _ (t k).property.2 X
        rw [hZero g n _ ht₀ X,ENNReal.toReal_zero] at hNat
        rw [WP.V5.Stage1.PantsEnergy.pantsEnergyCount_nonpositive H X _ ht₀]
        exact_mod_cast hNat
  · obtain ⟨hν,Q,hQ,hAll,hLaw,hGap,_⟩ := source_arbitrary_genus_actual_point_and_gap_law
      G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE gs ns c hc hgs hn
    exact ⟨hν,Q,hQ,hAll,hLaw,hGap⟩

end WP.V5.Task2.CriticalMoving.Wrappers
