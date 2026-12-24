import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SourceArbitrary
import Papers.WP.Proof.Spectral.CriticalMatching.UniformCuspidalExclusion.SequenceLimits
import Papers.WP.Proof.Spectral.CriticalMatching.PositiveCuspZeroDensity.PrefixMean
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedTrial
import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.ListedActual
import Papers.WP.Proof.Spectral.VanishingGap
import Papers.WP.Proof.Spectral.Cusps.ActualShenWuGapProbability
import Papers.WP.Proof.Geometry.ActualFullCollarOnWP
import Papers.WP.Proof.Spectral.Funnel.Energy.ModelEnergyRange
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.GenusReindex

/-! The positive-cusp phase diagram on the actual original WP gap. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped ENNReal Topology
universe u v w z d

namespace WP.V5.Stage1.GapPhaseDiagram

open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.ActualTraceReview
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.PositiveCuspZeroDensity
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Spectral.SourceEigenfunctionRealization WP.Probability
open WP.V5.Stage1.CriticalActualGap WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.UniformCuspidalExclusion WP.V5.Stage1.GenusReindex
open WP.V5.Stage1.SupercriticalActualRates

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)

/-- Convergence in probability for the actual gap across varying WP spaces. -/
def GapConverges (g n : ℕ → ℕ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun i => (wpProbability G (g i) (n i)).real
      {X | ε ≤ |sourceActualGap W hGraph (g i) (n i) X-a|}) atTop (𝓝 0)

private theorem source_phase_gap_measurable (Reg : SpectralClassicalRegularity W hGraph)
    (g n : ℕ) :
    Measurable (sourceActualGap W hGraph g n) := by
  unfold sourceActualGap
  split_ifs with hs
  · exact Reg.gapMeasurable g n hs
  · exact measurable_const

private theorem actual_zero_density_gap_quarter_from_prefix
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
    (Reg : SpectralClassicalRegularity W hGraph) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 1 ≤ n g)
    (hPrefix : ∀ t : ℝ, 0 < t → t < 1/4 →
      Tendsto (fun g => ∫⁻ X, sourcePositiveCount W hGraph Reg g (n g) t X
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    GapConverges W hGraph id n (1/4) := by
  intro ε hε
  let t : ℝ := max (1/4-ε) (1/8)
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) (le_max_right _ _)
  have ht₁ : t < 1/4 := max_lt (sub_lt_self _ hε) (by norm_num)
  have hMean := hPrefix t ht₀ ht₁
  have hReal := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hMean
  have hLim : Tendsto (fun g => (∫⁻ X, sourcePositiveCount W hGraph Reg g (n g) t X
      ∂wpProbability G g (n g)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using hReal
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hLim
  filter_upwards [eventually_ge_atTop (2:ℕ),hPos,
    hMean.eventually_lt_const (by norm_num : (0:ℝ≥0∞) < 1)] with g hg hng hFin
  have hs : Stable g (n g) := by unfold Stable; omega
  have hMem : {X : G.Moduli g (n g) (fun _=>0) | ε ≤ |sourceActualGap W hGraph g (n g) X-1/4|} ⊆
      {X | 1 ≤ sourcePositiveCount W hGraph Reg g (n g) t X} := by
    intro X hX
    have hEq := positive_cusp_source_gap_eq_firstGap hGraph Reg g (n g) hs (by omega) X
    have hQ : sourceActualGap W hGraph g (n g) X ≤ 1/4 :=
      hEq.trans_le (firstGap_bounds _).2
    have hX' : sourceActualGap W hGraph g (n g) X ≤ 1/4-ε := by
      change ε ≤ |sourceActualGap W hGraph g (n g) X-1/4| at hX
      rw [abs_of_nonpos (sub_nonpos.mpr hQ)] at hX
      linarith only [hX]
    have hNe := (positive_cusp_source_gap_le_iff_count_ne_zero hGraph Reg g (n g) hs
      (by omega) X t ht₁).mp (hX'.trans (le_max_left _ _))
    have hCount : sourcePositiveCount W hGraph Reg g (n g) t X =
        ((sourceActualPoint W hGraph Reg g (n g) X).count ActualOperator.LowEnergy
          (ModelGap.lowPrefixWindow t ht₁) : ℝ≥0∞) := by
      rw [sourcePositiveCount_of_stable W hGraph Reg g (n g) hs t X,←sourceActualPoint_of_stable W hGraph Reg g (n g) hs]
      exact PointMeasure.count_spec ActualOperator.LowEnergy (sourceActualPoint W hGraph Reg g (n g) X)
        (ModelGap.lowPrefixWindow t ht₁)
    change 1 ≤ sourcePositiveCount W hGraph Reg g (n g) t X
    rw [hCount] at hNe ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hNe (by simp only [h,Nat.cast_zero]))
  have hMarkov := meas_ge_le_lintegral_div (μ:=wpProbability G g (n g))
    (sourcePositiveCount_measurable W hGraph Reg g (n g) t).aemeasurable
    (by norm_num : (1:ℝ≥0∞) ≠ 0) (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
  have hBound := (measure_mono hMem).trans (by simpa only [div_one] using hMarkov)
  exact ENNReal.toReal_mono (hFin.ne_top) hBound

/-- The count estimate at every fixed energy below one quarter gives the
actual positive-cusp subcritical convergence in Corollary 15.9. -/
theorem actual_zero_density_gap_quarter
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (b : HuangBump) (n : ℕ → ℕ) (hPos : ∀ᶠ g in atTop, 1 ≤ n g)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 0)) :
    GapConverges W hGraph id n (1/4) := by
  apply actual_zero_density_gap_quarter_from_prefix A B W hGraph Reg n hPos
  intro t ht₀ ht₁
  exact (actual_positive_cusp_zero_density_prefix_mean G H A B W D hGraph S RH Reg
    b n hPos hn t ht₀ ht₁).2

/-- The subcritical positive-cusp phase of Corollary 15.9, with the same
native J.12 count supplying the vanishing physical low prefix. -/
theorem actual_zero_density_gap_quarter_of_native_bruin
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (b : HuangBump) (p : HuangPolynomialData G H A b) (n : ℕ → ℕ) (hPos : ∀ᶠ g in atTop, 1 ≤ n g)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 0))
    (hNative : ∀ ε : ℝ, 0 < ε → ε < 1/4 →
      NativeBruinDetectorSource.{u,v,w,d} A B W b p.length ε p.length_ge_one) :
    GapConverges W hGraph id n (1/4) := by
  apply actual_zero_density_gap_quarter_from_prefix A B W hGraph Reg n hPos
  intro t ht₀ ht₁
  exact (actual_positive_cusp_zero_density_prefix_mean_of_native_bruin G H A B W D
    hGraph S RH Reg b p n hPos hn t ht₀ ht₁
    (hNative (1/4-t) (sub_pos.mpr ht₁) (sub_lt_self _ ht₀))).2

/-- The recorded short-pants probability and the SAME closed operator
give the fast-cusp direction of Corollary 15.9, in every density regime. -/
theorem actual_fast_density_gap_zero
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
    (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (SW : ShenWuPantsBound H) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) :
    GapConverges W hGraph id n 0 := by
  intro ε hε
  let t : ℝ := min (ε/2) (1/8)
  have ht₀ : 0 < t := lt_min (by positivity) (by norm_num)
  have htε : t ≤ ε := (min_le_left _ _).trans (by linarith only [hε])
  have ht₁ : t < 1/4 := (min_le_right _ _).trans_lt (by norm_num)
  have hEigen := WP.Spectral.vanishing_spectral_gap P G H S SW n hn t ht₀
  have hn₂ := WP.Spectral.fast_cusps_eventually_two n hn
  have hμ := WP.Spectral.wpProbability_eventually_probability P G n (hn₂.mono fun _ h => by omega)
  let good (g : ℕ) := {X : G.Moduli g (n g) (fun _=>0) | sourceActualGap W hGraph g (n g) X < t}
  have hGood : Tendsto (fun g => (wpProbability G g (n g)).real (good g)) atTop (𝓝 1) := by
    refine hEigen.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2:ℕ),hn₂,hμ] with g hg hng hm
      let : IsProbabilityMeasure (wpProbability G g (n g)) := hm
      have hs : Stable g (n g) := by unfold Stable; omega
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro X ⟨l,hl,hl₁⟩
      have he := actual_gap_le_listed_source_eigenvalue A B W S RH hGraph g (n g) hs
        (by omega) X 1 l hl (hl₁.trans ht₁)
      have hEq : sourceActualGap W hGraph g (n g) X =
          actualGapVariable (literalFamily W hGraph g (n g) hs) X := dite_eq_left hs
      exact hEq.trans_le he |>.trans_lt hl₁
    · filter_upwards [hμ] with g hg
      let := hg
      simpa only [probReal_univ] using (measureReal_mono
        (μ:=wpProbability G g (n g)) (subset_univ (good g)))
  have hComp : Tendsto (fun g => 1-(wpProbability G g (n g)).real (good g)) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub hGood
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hComp
  filter_upwards [hμ,eventually_ge_atTop (2:ℕ),hn₂] with g hg hg₂ hng
  let := hg
  have hs : Stable g (n g) := by unfold Stable; omega
  have hMeas : MeasurableSet (good g) :=
    measurableSet_lt (source_phase_gap_measurable W hGraph Reg g (n g)) measurable_const
  have hSub : {X : G.Moduli g (n g) (fun _=>0) | ε ≤ |sourceActualGap W hGraph g (n g) X-0|} ⊆
      (good g)ᶜ := by
    intro X hX
    have hEq := positive_cusp_source_gap_eq_firstGap hGraph Reg g (n g) hs (by omega) X
    have hNonneg : 0 ≤ sourceActualGap W hGraph g (n g) X := hEq.symm ▸ (firstGap_bounds _).1
    change ε ≤ |sourceActualGap W hGraph g (n g) X-0| at hX
    rw [sub_zero,abs_of_nonneg hNonneg] at hX
    exact not_lt_of_ge (htε.trans hX)
  simpa only [id_eq,measureReal_compl hMeas,probReal_univ] using
    (measureReal_mono (μ:=wpProbability G g (n g)) hSub)

private theorem gap_wp_eventually_probability
    (Reg : SpectralClassicalRegularity W hGraph) (g n : ℕ → ℕ)
    (hg : Tendsto g atTop atTop) :
    ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (g i) (n i)) := by
  filter_upwards [hg.eventually_ge_atTop (2:ℕ)] with i hi
  have hs : Stable (g i) (n i) := by unfold Stable; omega
  exact wpProbability_isProbabilityMeasure G (g i) (n i) hs (Reg.uniformRegularity.1 _ _ hs)

private theorem gap_converges_subsequence {g n φ : ℕ → ℕ} {a : ℝ}
    (h : GapConverges W hGraph g n a) (hφ : StrictMono φ) :
    GapConverges W hGraph (g ∘ φ) (n ∘ φ) a := by
  intro ε hε
  simpa only [Function.comp_def] using (h ε hε).comp hφ.tendsto_atTop

private theorem gap_converges_unique (Reg : SpectralClassicalRegularity W hGraph)
    {g n : ℕ → ℕ} (hg : Tendsto g atTop atTop) {a b : ℝ}
    (ha : GapConverges W hGraph g n a) (hb : GapConverges W hGraph g n b) : a=b := by
  by_contra hne
  let δ := |a-b|/3
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hSmall := ((ha δ hδ).add (hb δ hδ)).eventually (gt_mem_nhds (show 0+0 < (1:ℝ) by norm_num))
  obtain ⟨i,hi,hm⟩ := (hSmall.and (gap_wp_eventually_probability W hGraph Reg g n hg)).exists
  let μ := wpProbability G (g i) (n i)
  let : IsProbabilityMeasure μ := hm
  let Xty := G.Moduli (g i) (n i) (fun _ => 0)
  let U : Set Xty := {X | δ ≤ |sourceActualGap W hGraph (g i) (n i) X-a|}
  let V : Set Xty := {X | δ ≤ |sourceActualGap W hGraph (g i) (n i) X-b|}
  have hCover : (univ : Set Xty) ⊆ U ∪ V := by
    intro X _
    by_contra hx
    have h1 : |a-sourceActualGap W hGraph (g i) (n i) X| < δ := by
      rw [abs_sub_comm]
      exact lt_of_not_ge (fun h => hx (Or.inl h))
    have h2 : |sourceActualGap W hGraph (g i) (n i) X-b| < δ :=
      lt_of_not_ge (fun h => hx (Or.inr h))
    have ht := abs_sub_le a (sourceActualGap W hGraph (g i) (n i) X) b
    dsimp [δ] at h1 h2
    linarith only [ht,h1,h2,abs_nonneg (a-b)]
  have h : (1:ℝ≥0∞) ≤ μ U + μ V := by
    rw [←measure_univ (μ:=μ)]
    exact (measure_mono hCover).trans (measure_union_le _ _)
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) h
  rw [ENNReal.toReal_one,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR
  exact (not_lt_of_ge hR) hi

private def gapDistanceTest (a : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min |x-a| 1)
    ((continuous_id.sub continuous_const).abs.min continuous_const) 1 (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _)

private theorem gap_distance_integral_zero
    (Reg : SpectralClassicalRegularity W hGraph) {g n : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (a : ℝ) (ha : GapConverges W hGraph g n a) :
    Tendsto (fun i => ∫ X, gapDistanceTest a (sourceActualGap W hGraph (g i) (n i) X)
      ∂wpProbability G (g i) (n i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [(ha δ hδ).eventually (gt_mem_nhds hδ),
      gap_wp_eventually_probability W hGraph Reg g n hg] with i hSmall hm
  let μ := wpProbability G (g i) (n i)
  let : IsProbabilityMeasure μ := hm
  let Xty := G.Moduli (g i) (n i) (fun _ => 0)
  let f : Xty → ℝ := sourceActualGap W hGraph (g i) (n i)
  let E : Set Xty := {X | δ ≤ |f X-a|}
  let u : Xty → ℝ := fun X => gapDistanceTest a (f X)
  have hf : Measurable f := source_phase_gap_measurable W hGraph Reg _ _
  have hE : MeasurableSet E := measurableSet_le measurable_const ((hf.sub_const a).abs)
  have h₀ (X : Xty) : 0 ≤ u X := le_min (abs_nonneg _) zero_le_one
  have h₁ (X : Xty) : u X ≤ 1 := min_le_right _ _
  have hu : Integrable u μ :=
    Integrable.of_bound ((gapDistanceTest a).continuous.measurable.comp hf).aestronglyMeasurable 1
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs,abs_of_nonneg (h₀ X)]; exact h₁ X)
  have hR : Integrable (E.indicator (fun _ : Xty => (1:ℝ))) μ := (integrable_const 1).indicator hE
  have hPoint (X : Xty) : u X ≤ δ+E.indicator (fun _ : Xty => (1:ℝ)) X := by
    by_cases hX : X ∈ E
    · rw [indicator_of_mem hX]
      exact (h₁ X).trans (le_add_of_nonneg_left hδ.le)
    · rw [indicator_of_notMem hX,add_zero]
      exact (min_le_left _ _).trans (le_of_lt (lt_of_not_ge (show ¬δ ≤ |f X-a| from hX)))
  have h := integral_mono hu ((integrable_const δ).add hR) hPoint
  change (∫ X, u X ∂μ) ≤ ∫ X, δ+E.indicator (fun _ : Xty => (1:ℝ)) X ∂μ at h
  rw [integral_add (integrable_const δ) hR, integral_const, probReal_univ, one_smul,
    integral_indicator hE,integral_const,smul_eq_mul,mul_one] at h
  change (∫ X,u X ∂μ) ≤ δ+(μ.restrict E univ).toReal at h
  rw [Measure.restrict_apply_univ] at h
  change dist (∫ X,u X ∂μ) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg h₀)]
  exact h.trans_lt (show δ+μ.real E < ε by linarith only [hSmall,show δ=ε/2 from rfl])

private theorem fast_genus_no_density_bound (F : ℕ → ℕ → ℝ) (a : ℝ)
    (indexed : ∀ m : ℕ → ℕ, Tendsto (fun j => (m j:ℝ)/Real.sqrt j) atTop atTop →
      Tendsto (fun g => F g (m g)) atTop (𝓝 a))
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (hn : Tendsto (fun i => (n i:ℝ)/Real.sqrt (g i)) atTop atTop) :
    Tendsto (fun i => F (g i) (n i)) atTop (𝓝 a) := by
  classical
  by_contra h
  rw [Filter.tendsto_def] at h
  push Not at h
  obtain ⟨U,hU,hFail⟩ := h
  obtain ⟨u,hu,hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp hFail)
  obtain ⟨v,hv,hgv⟩ := strictMono_subseq_of_tendsto_atTop (hg.comp hu.tendsto_atTop)
  let φ := u ∘ v
  have hφ : StrictMono φ := hu.comp hv
  have hG : StrictMono (g ∘ φ) := hgv
  let m := Function.extend (g ∘ φ) (n ∘ φ) id
  have hm (i : ℕ) : m (g (φ i)) = n (φ i) := hG.injective.extend_apply (n ∘ φ) id i
  have hM : Tendsto (fun j => (m j:ℝ)/Real.sqrt j) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    obtain ⟨k,hk⟩ := eventually_atTop.1 ((hn.comp hφ.tendsto_atTop).eventually_ge_atTop t)
    filter_upwards [eventually_ge_atTop (g (φ k)),supercritical_linear_cusps_fast.eventually_ge_atTop t]
      with j hj hbase
    by_cases hR : j ∈ range (g ∘ φ)
    · obtain ⟨i,rfl⟩ := hR
      rw [show m ((g ∘ φ) i) = n (φ i) from hm i]
      exact hk i (hG.le_iff_le.mp hj)
    · have he : m j = j := Function.extend_apply' _ _ _ hR
      rwa [he]
  have hC := (indexed m hM).comp hG.tendsto_atTop
  obtain ⟨i,hi⟩ := (hC.eventually hU).exists
  change F (g (φ i)) (m (g (φ i))) ∈ U at hi
  rw [hm] at hi
  exact hBad (v i) hi

private theorem nonnegative_seq_subsequence (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (r ∘ φ) atTop atTop ∨ ∃ c : ℝ, 0 ≤ c ∧ Tendsto (r ∘ φ) atTop (𝓝 c)) := by
  obtain ⟨q,φ,hφ,hq⟩ := CompactSpace.tendsto_subseq (ENNReal.ofReal ∘ r)
  refine ⟨φ,hφ,?_⟩
  by_cases h : q = ⊤
  · subst q
    refine Or.inl (tendsto_atTop.2 fun t => ?_)
    filter_upwards [hq.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top : ENNReal.ofReal t < ⊤))]
      with i hi
    exact le_of_not_gt (fun hlt => (not_lt_of_ge (ENNReal.ofReal_le_ofReal hlt.le)) hi)
  · refine Or.inr ⟨q.toReal,ENNReal.toReal_nonneg,?_⟩
    have ht := (ENNReal.tendsto_toReal h).comp hq
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hr _)] using ht

private theorem model_gap_nonconstant (c : ℝ) (hc : 0 < c)
    (Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
    (hVoid : ∀ s : ℝ, 0 ≤ s → (Q : Measure _) {ξ | modelEnergy s < firstGap ξ} =
      ENNReal.ofReal (Real.exp (-(c^2/(4*Real.pi^2)*(Real.cosh (s/2)-1))))) (a : ℝ) :
    ¬ ∀ᵐ ξ ∂(Q : Measure _), firstGap ξ = a := by
  let E := {ξ : PointMeasure ActualOperator.LowEnergy | modelEnergy 1 < firstGap ξ}
  have hE : MeasurableSet E := measurableSet_lt measurable_const firstGap_measurable
  have hv : (Q : Measure _) E =
      ENNReal.ofReal (Real.exp (-(c^2/(4*Real.pi^2)*(Real.cosh (1/2)-1)))) := hVoid 1 (by norm_num)
  have h0 : 0 < (Q : Measure _) E := by
    rw [hv]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hCosh : 1 < Real.cosh (1/2:ℝ) := Real.one_lt_cosh.mpr (by norm_num)
  have hMass : 0 < c^2/(4*Real.pi^2)*(Real.cosh (1/2)-1) :=
    mul_pos (by positivity) (sub_pos.mpr hCosh)
  have h1 : (Q : Measure _) E < 1 := by
    rw [hv,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hMass))
  intro he
  by_cases ha : modelEnergy 1 < a
  · have h := (ae_iff_measure_eq hE.nullMeasurableSet).mp
      (he.mono (fun _ hξ => by rwa [hξ]))
    rw [measure_univ] at h
    exact (ne_of_lt h1) h
  · have h := measure_eq_zero_iff_ae_notMem.mpr
      (he.mono (fun ξ hξ => show ξ ∉ E from fun hh => ha (hξ ▸ hh)))
    exact (ne_of_gt h0) h

private theorem critical_gap_not_converges (Reg : SpectralClassicalRegularity W hGraph)
    {g n : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
    (hLaw : LawConverges (fun i => wpProbability G (g i) (n i))
      (fun i => sourceActualGap W hGraph (g i) (n i)) Q firstGap)
    (hNon : ∀ a : ℝ, ¬ ∀ᵐ ξ ∂(Q : Measure _), firstGap ξ = a)
    (a : ℝ) : ¬ GapConverges W hGraph g n a := by
  intro h
  have hZ := gap_distance_integral_zero W hGraph Reg hg a h
  have hInt : (∫ ξ, gapDistanceTest a (firstGap ξ) ∂(Q : Measure _)) = 0 :=
    tendsto_nhds_unique (hLaw (gapDistanceTest a)) hZ
  let u := fun ξ : PointMeasure ActualOperator.LowEnergy => gapDistanceTest a (firstGap ξ)
  have hu : 0 ≤ u := fun _ => le_min (abs_nonneg _) zero_le_one
  have huI : Integrable u (Q : Measure _) :=
    Integrable.of_bound ((gapDistanceTest a).continuous.measurable.comp firstGap_measurable).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ => by
        change ‖u ξ‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (hu ξ)]
        exact min_le_right _ _)
  apply hNon a
  filter_upwards [(integral_eq_zero_iff_of_nonneg hu huI).mp hInt] with ξ hξ
  by_contra hne
  exact (ne_of_gt (lt_min (abs_pos.mpr (sub_ne_zero.mpr hne)) zero_lt_one)) hξ

private theorem gap_phase_endpoints_from_all_sequences (Reg : SpectralClassicalRegularity W hGraph)
    (hSub : ∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop → (∀ i, 1 ≤ ns i) →
      Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i)) atTop (𝓝 0) →
      GapConverges W hGraph gs ns (1/4))
    (hFast : ∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i)) atTop atTop →
      GapConverges W hGraph gs ns 0)
    (hNoDet : ∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop → ∀ c : ℝ, 0 < c →
      Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i)) atTop (𝓝 c) →
      ∀ a : ℝ, ¬ GapConverges W hGraph gs ns a)
    (n : ℕ → ℕ) (hPos : ∀ g, 1 ≤ n g) :
    let r := fun g : ℕ => (n g:ℝ)/Real.sqrt g
    (GapConverges W hGraph id n (1/4) ↔ Tendsto r atTop (𝓝 0)) ∧
    (GapConverges W hGraph id n 0 ↔ Tendsto r atTop atTop) ∧
    ∀ a : ℝ, 0 < a → a < 1/4 → ¬ GapConverges W hGraph id n a := by
  intro r
  have hNonneg (g : ℕ) : 0 ≤ r g := div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨⟨?_,fun h => hSub id n tendsto_id hPos h⟩,⟨?_,fun h => hFast id n tendsto_id h⟩,?_⟩
  · intro hGap
    by_contra hn
    rw [Metric.tendsto_nhds] at hn
    push Not at hn
    obtain ⟨δ,hδ,hFail⟩ := hn
    have hf : ∃ᶠ g in atTop, δ ≤ r g := (not_eventually.mp hFail).mono (fun g hg => by
      have hh : δ ≤ dist (r g) 0 := not_not.mp hg
      rwa [Real.dist_eq,sub_zero,abs_of_nonneg (hNonneg g)] at hh)
    obtain ⟨u,hu,hLarge⟩ := extraction_of_frequently_atTop hf
    obtain ⟨v,hv,hLimit⟩ := nonnegative_seq_subsequence (r ∘ u) (fun i => hNonneg (u i))
    let gs := u ∘ v
    have hgs : StrictMono gs := hu.comp hv
    have hGap' : GapConverges W hGraph gs (n ∘ gs) (1/4) :=
      by simpa only [Function.id_comp] using
        (gap_converges_subsequence W hGraph (g:=id) (n:=n) (φ:=gs) hGap hgs)
    rcases hLimit with htop|⟨c,_,hc⟩
    · exact (by norm_num : (1/4:ℝ) ≠ 0)
        (gap_converges_unique W hGraph Reg hgs.tendsto_atTop hGap'
          (hFast gs (n ∘ gs) hgs.tendsto_atTop htop))
    · have hdc : δ ≤ c := ge_of_tendsto' hc (fun i => hLarge (v i))
      exact hNoDet gs (n ∘ gs) hgs.tendsto_atTop c (hδ.trans_le hdc) hc (1/4) hGap'
  · intro hGap
    by_contra hn
    rw [tendsto_atTop] at hn
    push Not at hn
    obtain ⟨K,hFail⟩ := hn
    have hf : ∃ᶠ g in atTop, r g < K :=
      (not_eventually.mp hFail).mono (fun _ h => not_not.mp h)
    obtain ⟨u,hu,hSmall⟩ := extraction_of_frequently_atTop hf
    obtain ⟨v,hv,hLimit⟩ := nonnegative_seq_subsequence (r ∘ u) (fun i => hNonneg (u i))
    let gs := u ∘ v
    have hgs : StrictMono gs := hu.comp hv
    have hGap' : GapConverges W hGraph gs (n ∘ gs) 0 :=
      by simpa only [Function.id_comp] using
        (gap_converges_subsequence W hGraph (g:=id) (n:=n) (φ:=gs) hGap hgs)
    rcases hLimit with htop|⟨c,hc₀,hc⟩
    · obtain ⟨i,hi⟩ := (htop.eventually_ge_atTop K).exists
      exact (not_lt_of_ge hi) (hSmall (v i))
    · rcases eq_or_lt_of_le hc₀ with hzero|hpos
      · subst c
        exact (by norm_num : (0:ℝ) ≠ 1/4)
          (gap_converges_unique W hGraph Reg hgs.tendsto_atTop hGap'
            (hSub gs (n ∘ gs) hgs.tendsto_atTop (fun i => hPos (gs i)) hc))
      · exact hNoDet gs (n ∘ gs) hgs.tendsto_atTop c hpos hc 0 hGap'
  · intro a ha haQ hGap
    obtain ⟨gs,hgs,hLimit⟩ := nonnegative_seq_subsequence r hNonneg
    have hGap' : GapConverges W hGraph gs (n ∘ gs) a :=
      by simpa only [Function.id_comp] using
        (gap_converges_subsequence W hGraph (g:=id) (n:=n) (φ:=gs) hGap hgs)
    rcases hLimit with htop|⟨c,hc₀,hc⟩
    · exact ha.ne' (gap_converges_unique W hGraph Reg hgs.tendsto_atTop hGap'
        (hFast gs (n ∘ gs) hgs.tendsto_atTop htop))
    · rcases eq_or_lt_of_le hc₀ with hzero|hpos
      · subst c
        exact haQ.ne (gap_converges_unique W hGraph Reg hgs.tendsto_atTop hGap'
          (hSub gs (n ∘ gs) hgs.tendsto_atTop (fun i => hPos (gs i)) hc))
      · exact hNoDet gs (n ∘ gs) hgs.tendsto_atTop c hpos hc a hGap'

open WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.FunnelEnergyProof
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

/-- The original fast-cusp branch on every cofinal genus sequence,
constructed from the actual short-pants trial on the original WP sample. -/
theorem actual_fast_density_gap_zero_of_original_pants
    (T : MulticurveTopology.{u,v,w,z} G H) (C : CollarGeometry G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B₀ : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource B₀)
    (hG₀ : SourceGraphCertificates W₀) (MI : MirzakhaniIntegration G H T)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hfast : Tendsto (fun i => (ns i : ℝ) / Real.sqrt (gs i)) atTop atTop) :
    GapConverges W₀ hG₀ gs ns 0 := by
  intro ε hε
  exact fast_genus_no_density_bound
    (fun g n => (wpProbability G g n).real {X | ε ≤ |sourceActualGap W₀ hG₀ g n X - 0|})
    0 (fun n hn => WP.V5.Spectral.ShortPantsResidual.wp_actual_fast_density_gap_zero
      T C RG AC Cuts W₀ hG₀ MI n hn ε hε) gs ns hg hfast


/-- Corollary 15.9 on the original normalized WP law and the actual
closed Laplacian. All three regimes, both converses, the critical void
law, and exclusion of a deterministic interior limit share this gap. -/
theorem original_actual_gap_phase_diagram
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (F : ActualFunnelFamily) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (n : ℕ → ℕ) (hPos : ∀ g, 1 ≤ n g) :
    let r := fun g : ℕ => (n g:ℝ)/Real.sqrt g
    ∃ hE : ModelEnergyRange,
      (GapConverges W hGraph id n (1/4) ↔ Tendsto r atTop (𝓝 0)) ∧
      (GapConverges W hGraph id n 0 ↔ Tendsto r atTop atTop) ∧
      (∀ c : ℝ, 0 < c → Tendsto r atTop (𝓝 c) →
        ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
          LawConverges (fun g => wpProbability G g (n g))
            (fun g => sourceActualGap W hGraph g (n g)) Q firstGap ∧
          (Q : Measure _) {ξ | 0 < firstGap ξ ∧ firstGap ξ < 1/4} = 1 ∧
          (∀ t : ℝ, 0 ≤ t → t < 1/4 → (Q : Measure _) {ξ | t < firstGap ξ} =
            ENNReal.ofReal (Real.exp (-((energyIntensity c hE)
              {e : ActualOperator.LowEnergy | e.val ≤ t}).toReal))) ∧
          (∀ s : ℝ, 0 ≤ s → (Q : Measure _) {ξ | modelEnergy s < firstGap ξ} =
            ENNReal.ofReal (Real.exp (-(c^2/(4*Real.pi^2)*(Real.cosh (s/2)-1))))) ∧
          (∀ a : ℝ, ¬ ∀ᵐ ξ ∂(Q : Measure _), firstGap ξ = a)) ∧
      ∀ a : ℝ, 0 < a → a < 1/4 → ¬ GapConverges W hGraph id n a := by
  intro r
  let hE := actual_model_energy_range
  refine ⟨hE, ?_⟩
  have hSub (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hp : ∀ i, 1 ≤ ns i)
      (h : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i)) atTop (𝓝 0)) :
      GapConverges W hGraph gs ns (1/4) := by
    intro ε hε
    apply positive_genus_reindex
      (fun g n => (wpProbability G g n).real {X | ε ≤ |sourceActualGap W hGraph g n X-1/4|})
      0 0 (by norm_num) _ gs ns hg hp h
    intro m hm hmr
    exact actual_zero_density_gap_quarter A B W D hGraph Reg S RH b m
      (Eventually.of_forall hm) hmr ε hε
  have hFast := actual_fast_density_gap_zero_of_original_pants T
    (WP.V5.Stage1.CollarLifted.actual_collar_geometry A.ambient T AC) RG AC Cuts W hGraph MI
  have hCritical (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (c : ℝ) (hc : 0<c)
      (h : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i)) atTop (𝓝 c)) :
      ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        LawConverges (fun i => wpProbability G (gs i) (ns i))
          (fun i => sourceActualGap W hGraph (gs i) (ns i)) Q firstGap ∧
        (Q : Measure _) {ξ | 0 < firstGap ξ ∧ firstGap ξ < 1/4} = 1 ∧
        (∀ t : ℝ, 0 ≤ t → t < 1/4 → (Q : Measure _) {ξ | t < firstGap ξ} =
          ENNReal.ofReal (Real.exp (-((energyIntensity c hE)
            {e : ActualOperator.LowEnergy | e.val ≤ t}).toReal))) ∧
        (∀ s : ℝ, 0 ≤ s → (Q : Measure _) {ξ | modelEnergy s < firstGap ξ} =
          ENNReal.ofReal (Real.exp (-(c^2/(4*Real.pi^2)*(Real.cosh (s/2)-1))))) ∧
        (∀ a : ℝ, ¬ ∀ᵐ ξ ∂(Q : Measure _), firstGap ξ = a) := by
    obtain ⟨hnu,Q,hP,_,_,hLaw,hEnds,hVoidEnergy⟩ := source_arbitrary_genus_actual_point_and_gap_law
      G H A B W D hGraph Reg S RH b FS BG J PC F T AC Cuts MI RG hE gs ns c hc hg h
    let : IsFiniteMeasureOnCompacts (energyIntensity c hE) := hnu
    have hVoid := ModelGap.original_model_gap_physical_formula c hE Q hP
    exact ⟨Q,hLaw,hEnds,hVoidEnergy,hVoid,model_gap_nonconstant c hc Q hVoid⟩
  have hNoDet (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (c : ℝ) (hc : 0<c)
      (hr : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i)) atTop (𝓝 c))
      (a : ℝ) : ¬ GapConverges W hGraph gs ns a := by
    obtain ⟨Q,hLaw,_,_,_,hNon⟩ := hCritical gs ns hg c hc hr
    exact critical_gap_not_converges W hGraph Reg hg Q hLaw hNon a
  obtain ⟨hQuarter,hZero,hInterior⟩ := gap_phase_endpoints_from_all_sequences W hGraph Reg
    hSub hFast hNoDet n hPos
  exact ⟨hQuarter,hZero,fun c hc h => hCritical id n tendsto_id c hc h,hInterior⟩


end WP.V5.Stage1.GapPhaseDiagram
