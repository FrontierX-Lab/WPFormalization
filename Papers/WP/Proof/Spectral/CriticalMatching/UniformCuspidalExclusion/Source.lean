import Papers.WP.Proof.Spectral.CriticalMatching.UniformCuspidalExclusion.SequenceLimits
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCuspidalExclusion.ExpectedWindow
import Papers.WP.Proof.Spectral.CriticalMatching.PositiveCuspZeroDensity.PrefixMean
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.CompactStats

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.UniformCuspidalExclusion
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Stage1.HuangPrefixCDF
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal _root_.Topology


open WP.V5.Stage1.SharpCountMatching WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

open WP.Critical WP.Probability WP.V5.Stage1.ActualEtaMatching WP.V5.Stage1.GoodPantsLowerCount

open WP.V5.Stage1.BudgetedCuspidalExclusion WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.EnergyIncrement WP.V5.Stage1.PantsEnergy


open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.PositiveCuspZeroDensity

/-- The entire original positive-cusp uniform expected-exclusion target.
The zero-density subsequence is controlled by the actual total-count budget,
not by a closed-surface probability bound or a supplied uniform mean field. -/
theorem source_uniform_actual_cuspidal_exclusion {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)
    (FS:SchulzeExact.NormalSourceFamily)(BG:∀s:Waist,CoreGeodesicBackground s)
    (J:PlanarJordanClassics)(PC:PlanarRegionClassics)
    (F:ActualFunnelFamily)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A.ambient T)
    (Cuts:ActualCutRealizationData A.ambient T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hE:ModelEnergyRange)
 : UniformCuspidalExclusionTarget B (literalFamily W hGraph) (literalCuspData W hGraph)
      R.uniformRegularity:=by
  intro M ε hM hε hε4
  let t:ℝ:=1/4-ε
  have ht0:0<t:=by dsimp [t];linarith
  have ht4:t<1/4:=by dsimp [t];linarith
  let Q:ℕ→ℕ→ENNReal:=fun g n=>∫⁻X:G.Moduli g n (fun _=>0),
    sourceCuspWindow W hGraph g n t X ∂wpProbability G g n
  have hAll:∀c:ℝ,0≤c→∀m:ℕ→ℕ,(∀g,1≤ m g)→
      Tendsto (fun g:ℕ=>(m g:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c)→
      Tendsto (fun g=>Q g (m g)) atTop (𝓝 0):=by
    intro c hc m hpos hm
    rcases hc.eq_or_lt with hzero|hcpos
    · subst c
      have hN:=(actual_positive_cusp_zero_density_prefix_mean G H A B W D hGraph S RH R b m
        (Eventually.of_forall hpos) hm t ht0 ht4).2
      apply ENNReal.tendsto_nhds_zero.2
      intro δ hδ
      filter_upwards [ENNReal.tendsto_nhds_zero.1 hN δ hδ] with g hg
      apply le_trans (b:=∫⁻X:G.Moduli g (m g) (fun _=>0),
        sourcePositiveCount W hGraph R g (m g) t X ∂wpProbability G g (m g)) ?_ hg
      apply lintegral_mono
      intro X
      exact (sourceCuspWindow_le_total W hGraph R g (m g) t ht4 X).trans_eq
        (sourcePositiveCountNat_cast W hGraph R g (m g) t ht4 X)
    · exact source_actual_cuspidal_prefix_mean_tendsto_zero G H A B W D hGraph R S RH b
        FS BG J PC F T AC Cuts MI hE m c hcpos hm t ht0 ht4
  have hUniform:=uniform_positive_cusp_envelope M hM Q (by
    intro gs ns hgs hpos c hc hlim
    exact positive_genus_reindex Q 0 c hc.1 (hAll c hc.1) gs ns hgs hpos hlim)
  apply ENNReal.tendsto_nhds_zero.2
  intro δ hδ
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hUniform δ hδ] with g hg
  apply iSup_le
  intro n
  have hp:(∫⁻X:G.Moduli g n.val (fun _=>0),
      cuspWindowCount B (literalFamily W hGraph) (literalCuspData W hGraph)
        g n.val n.property.2.2 ε X ∂wpProbability G g n.val)≤Q g n.val:=by
    apply lintegral_mono
    intro X
    change Cusps.cuspidalLowMeasure ((literalCuspData W hGraph).atlas g n.val n.property.2.2 X)
      (hGraph g n.val n.property.2.2 X) {e|0<e.val ∧ e.val≤t}≤
      sourceCuspWindow W hGraph g n.val t X
    rw [sourceCuspWindow,dite_eq_left n.property.2.2]
    exact measure_mono (fun _ h=>h.2)
  exact hp.trans ((le_iSup_of_le ⟨n.val,n.property.1,n.property.2.1⟩ le_rfl).trans hg)

open WP.V5.Stage1.CriticalActualGap WP.V5.Stage1.CriticalSplit WP.V5.Stage1.CriticalMatching
open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)

private theorem sourceCuspWindow_eq_positive_count {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) :
    sourceCuspWindow W hGraph g n t X =
      cuspWindowCount B (literalFamily W hGraph) (literalCuspData W hGraph) g n hs (1/4-t) X := by
  let Γ := (sourceLift W g n hs X).group
  let C := (literalCuspData W hGraph).atlas g n hs X
  let D := hGraph g n hs X
  let μ := Cusps.cuspidalLowMeasure C D
  let z : ActualOperator.LowEnergy := ⟨0,by norm_num⟩
  have hz : μ {z} = 0 := by
    have hdom := cuspidalLowMeasure_le_total Γ C D {z}
    rw [lowEnergyMeasure_singleton Γ D z] at hdom
    exact le_antisymm (by simpa [z] using hdom) bot_le
  rw [sourceCuspWindow,dite_eq_left hs]
  change μ {e | e.val ≤ t} = μ {e | 0 < e.val ∧ e.val ≤ 1/4-(1/4-t)}
  rw [show (1/4:ℝ)-(1/4-t)=t by ring]
  apply le_antisymm
  · have hSub : {e : ActualOperator.LowEnergy | e.val ≤ t} ⊆
        {e | 0 < e.val ∧ e.val ≤ t} ∪ {z} := by
      intro e he
      by_cases h : 0 < e.val
      · exact Or.inl ⟨h,he⟩
      · exact Or.inr (Subtype.ext (le_antisymm (le_of_not_gt h) e.property.1))
    exact (measure_mono hSub).trans (by simpa only [hz,add_zero] using
      (measure_union_le (μ := μ) {e | 0 < e.val ∧ e.val ≤ t} {z}))
  · exact measure_mono (fun _ he => he.2)

/-- Equation (15.6) on the actual closed subquarter window along arbitrary
genus and positive-cusp sequences in its uniform envelope. -/
theorem source_uniform_closed_cuspidal_window_along_sequences
    (R : SpectralClassicalRegularity W hGraph)
    (hUniform : UniformCuspidalExclusionTarget B (literalFamily W hGraph) (literalCuspData W hGraph)
      R.uniformRegularity)
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop) (M : ℝ) (hM : 0 < M)
    (hEnv : ∀ᶠ i in atTop, 1 ≤ ns i ∧ (ns i:ℝ) ≤ M*Real.sqrt (gs i:ℝ))
    (t : ℝ) (ht : 0 < t) (hT : t < 1/4) :
    Tendsto (fun i => ∫⁻ X, sourceCuspWindow W hGraph (gs i) (ns i) t X
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) ∧
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      {X | sourceCuspWindow W hGraph (gs i) (ns i) t X ≠ 0}) atTop (𝓝 0) := by
  let μ (i : ℕ) := wpProbability G (gs i) (ns i)
  let U (i : ℕ) := sourceCuspWindow W hGraph (gs i) (ns i) t
  let ε := 1/4-t
  have hLimit := (hUniform M ε hM (sub_pos.mpr hT) (sub_lt_self _ ht)).comp hgs
  have hMean : Tendsto (fun i => ∫⁻ X, U i X ∂μ i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hgs.eventually (eventually_ge_atTop (2:ℕ)),hEnv] with i hi hNi
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    rw [show (∫⁻ X, U i X ∂μ i) =
      ∫⁻ X, cuspWindowCount B (literalFamily W hGraph) (literalCuspData W hGraph)
        (gs i) (ns i) hs ε X ∂μ i from lintegral_congr (fun X =>
          sourceCuspWindow_eq_positive_count W hGraph hs X t)]
    exact le_iSup (fun n : {n : ℕ // 1 ≤ n ∧ (n:ℝ) ≤ M*Real.sqrt (gs i:ℝ) ∧ WP.Stable (gs i) n} =>
      ∫⁻ X, cuspWindowCount B (literalFamily W hGraph) (literalCuspData W hGraph)
        (gs i) n.val n.property.2.2 ε X ∂wpProbability G (gs i) n.val) ⟨ns i,hNi.1,hNi.2,hs⟩
  refine ⟨hMean,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMean
    (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro i
  have hEvent : {X | U i X ≠ 0} = {X | 1 ≤ U i X} := by
    ext X
    change U i X ≠ 0 ↔ 1 ≤ U i X
    rw [show U i X = _ from (actualCuspidalPoint_prefix W hGraph R (gs i) (ns i) t hT X).symm]
    rw [Nat.cast_ne_zero,←Nat.cast_one (R := ℝ≥0∞),Nat.cast_le]
    exact Nat.one_le_iff_ne_zero.symm
  change μ i {X | U i X ≠ 0} ≤ ∫⁻ X, U i X ∂μ i
  rw [hEvent]
  simpa only [one_mul] using mul_meas_ge_le_lintegral (μ := μ i)
    (sourceCuspWindow_measurable W hGraph R (gs i) (ns i) t hT) 1

/-- A vanishing actual cusp count identifies the whole positive eigenspace
at every energy in the same closed window with the residual eigenspace. -/
theorem source_cusp_window_zero_means_full_residual
    (R : SpectralClassicalRegularity W hGraph) {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ)
    (hZero : sourceCuspWindow W hGraph g n t X = 0)
    (e : ActualOperator.LowEnergy) (he : 0 < e.val) (het : e.val ≤ t) :
    eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group (hGraph g n hs X)) e.val =
      Cusps.residualEigenspace ((literalCuspData W hGraph).atlas g n hs X) (hGraph g n hs X) e.val := by
  classical
  let C := (literalCuspData W hGraph).atlas g n hs X
  let D := hGraph g n hs X
  let U := Cusps.cuspidalEigenspace C D e.val
  have hAtom : Cusps.cuspidalLowMeasure C D {e} = extendedDimension U := by
    rw [Cusps.cuspidalLowMeasure,Measure.sum_apply _ (measurableSet_singleton e),tsum_eq_single e]
    · simp [he,U,Measure.smul_apply]
    · intro x hx
      split_ifs <;> simp [Measure.smul_apply,hx]
  rw [sourceCuspWindow,dite_eq_left hs] at hZero
  have hz : extendedDimension U = 0 := by
    rw [←hAtom]
    have hSub : ({e} : Set ActualOperator.LowEnergy) ⊆ {x | x.val ≤ t} :=
      singleton_subset_iff.mpr het
    exact le_antisymm ((measure_mono hSub).trans_eq hZero) bot_le
  have hBot : U = ⊥ := by
    by_contra h
    have hp := FunnelSmallSpectrumProof.one_le_extendedDimension_of_ne_bot U h
    rw [hz] at hp
    exact (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞) < 1)) hp
  have hSplit := (R.splitIdentification g n hs X).2.2.1 e.val e.property
  change _ = U ⊔ _ at hSplit
  rwa [hBot,bot_sup_eq] at hSplit

end WP.V5.Stage1.UniformCuspidalExclusion
