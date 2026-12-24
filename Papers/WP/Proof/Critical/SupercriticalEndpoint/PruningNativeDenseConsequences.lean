import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativePSEndpoint
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseOrderedLimit
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.CanonicalGapLaw
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LocalCount

/-! Theorem 18.3 on the same native full spectrum at both physical scales. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory TopologicalSpace WP WP.External WP.Probability WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.EndpointCuts
open WP.V5.Stage1.SupercriticalActualRates WP.V5.Stage1.ActualPointProcessMatching
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)

/-- The original inverse dilation recovers exactly the independently constructed
native A_g catalogue. -/
theorem native_source_dense_spectrum_inverse (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) :
    pointMeasureDilation (denseSpectrumInverseScale (P := P) g n)
      (nativeSourceDenseSpectrumPoint W hGraph S R g n X) =
        nativeSourceSpectrumPointAg W hGraph S R g n X := by
  rw [nativeSourceDenseSpectrumPoint,dite_eq_left ⟨hg,hn⟩,
    denseSpectrumInverseScale,dite_eq_left ⟨hg,hn⟩]
  dsimp only
  let a := denseSpectrumScaleRatio (P := P) g n hg hn
  apply pointMeasure_ext_toMeasure
  rw [pointMeasureDilation_toMeasure,pointMeasureDilation_toMeasure]
  rw [Measure.map_map
    (show Measurable (fun y : ℝ≥0 => a.val⁻¹ * y) from measurable_const.mul measurable_id)
    (show Measurable (fun y : ℝ≥0 => a.val * y) from measurable_const.mul measurable_id)]
  have hid : (fun y : ℝ≥0 => a.val⁻¹ * y) ∘ (fun y : ℝ≥0 => a.val * y) = id := by
    funext y
    simp only [Function.comp_apply,id_eq,←mul_assoc,inv_mul_cancel₀ a.property.ne',one_mul]
  rw [hid,Measure.map_id]

/-- The equivalent A_g limit is obtained directly from the original PS limit
on the same WP family. -/
theorem native_source_dense_spectrum_Ag_law_of_PS
    (n : ℕ → ℕ) (hn : DenseGrowth n) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hPS : LawConverges (fun g => wpProbability G g (n g))
      (fun g => nativeSourceDenseSpectrumPoint W hGraph S R g (n g)) Q id) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => nativeSourceSpectrumPointAg W hGraph S R g (n g)) Q id := by
  have h := lawConverges_dense_spectrum_inverse_scale n hn
    (fun g => nativeSourceDenseSpectrumPoint W hGraph S R g (n g))
    (fun g => native_source_dense_spectrum_point_measurable W hGraph S R g (n g)) Q hPS
  intro f
  apply (h f).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hk
  simp_rw [native_source_dense_spectrum_inverse W hGraph S R g (n g) hg hk]

/-- The physical spectral readout has the same individual eigenvalue in the
original repeated order. This equality compares arbitrary coincident modes. -/
private theorem source_orderedPoint_eq_scaled_rank
    (R₁ : AmbientSpectralRealization A S) {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (ξ : PointMeasure ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hprefix : ∀ t : ℝ≥0, ξ.toMeasure (Iic t) =
      ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
        {e | e.val ≤ (t : ℝ)/a})
    (j : ℕ) (ell : ℝ) (hell : S.positiveEigenvalue X (j+1) = some ell) (hell₄ : ell < 1/4) :
    orderedPoint ξ j = ENNReal.ofReal (a*ell) := by
  let t : ℝ≥0 := ⟨a*ell, mul_nonneg ha.le (S.positive X _ _ hell).le⟩
  have hquot : (t : ℝ)/a = ell := by
    change (a*ell)/a = ell
    exact mul_div_cancel_left₀ _ ha.ne'
  have hread (u : ℝ≥0) (hu : (u : ℝ)/a < 1/4) :
      orderedPoint ξ j ≤ (u : ℝ≥0∞) ↔
        ∃ e, S.positiveEigenvalue X (j+1) = some e ∧ e ≤ (u : ℝ)/a := by
    rw [orderedPoint_le_iff]
    have hcount := ξ.count_spec ℝ≥0 (nnrealPrefixWindow u)
    change ξ.toMeasure (Iic u) = _ at hcount
    rw [hprefix u, WP.V5.Spectral.PositiveBudgets.actual_prefix_eq_count A B W S R₁ hGraph
      g n hs X ((u : ℝ)/a) hu] at hcount
    rw [Nat.cast_inj] at hcount
    rw [← hcount]
    exact WP.V5.Spectral.PositiveBudgets.source_positive_count_has_rank_iff
      S X j ((u : ℝ)/a) (R₁.finite_below g n X _ hu)
  rw [← show (t : ℝ) = a*ell from rfl, ENNReal.ofReal_coe_nnreal]
  have hsmall : (t : ℝ)/a < 1/4 := by rwa [hquot]
  have hupper := (hread t hsmall).2 ⟨ell,hell,hquot.symm.le⟩
  apply le_antisymm hupper
  by_contra! hlt
  let u := (orderedPoint ξ j).toNNReal
  have hu : (u : ℝ≥0∞) = orderedPoint ξ j := ENNReal.coe_toNNReal hlt.ne_top
  have hut : (u : ℝ) < (t : ℝ) := by
    rw [NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe, hu]
    exact hlt
  have huell : (u : ℝ)/a < ell := by
    rw [← hquot]
    exact div_lt_div_of_pos_right hut ha
  obtain ⟨e,he,heb⟩ := (hread u (huell.trans hell₄)).1 hu.ge
  exact huell.not_ge ((Option.some.inj (hell.symm.trans he)).trans_le heb)

/-- When a positive subquarter rank is present, both original spectral
normalizations read the same actual indexed eigenvalue. -/
theorem native_source_dense_rank_eq_original
    (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (ell : ℝ)
    (hell : S.positiveEigenvalue X (j+1) = some ell) (hell₄ : ell < 1/4) :
    orderedPoint (nativeSourceDenseSpectrumPoint W hGraph S R g n X) j =
      ENNReal.ofReal ((physicalP*denseS P g n)*ell) ∧
    orderedPoint (nativeSourceSpectrumPointAg W hGraph S R g n X) j =
      ENNReal.ofReal (supercriticalScale P g n*ell) := by
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hPS := mul_pos hP (dense_parameters_positive P g n hg hn).2.2.2.2
  have hAg : 0 < supercriticalScale P g n := by
    unfold supercriticalScale
    exact mul_pos hP (Real.sqrt_pos.mpr (mul_pos (pantsScale_positive g n hg hn)
      (dense_parameters_positive P g n hg hn).2.2.2.1))
  exact ⟨source_orderedPoint_eq_scaled_rank W hGraph S R hs X _ _ hPS
    (native_source_dense_spectrum_point_prefix W hGraph S R g n hg hn hs X) j ell hell hell₄,
    source_orderedPoint_eq_scaled_rank W hGraph S R hs X _ _ hAg
    (fun t => native_source_spectrum_point_Ag_prefix W hGraph S R g n hg hn hs X t hAg) j ell hell hell₄⟩

private theorem denseGrowth_fast_cusps (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ hn
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg₀ : 0 ≤ (g : ℝ) := by positivity
  have hle : Real.sqrt (g : ℝ) ≤ g := by
    have hsq : (g : ℝ) ≤ (g : ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hg') hg₀]
    simpa only [Real.sqrt_sq hg₀] using Real.sqrt_le_sqrt hsq
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith)) hle

/-- Pointwise ordering and the Poisson limit are on the same original spectrum.
The output is the ordinary real vector of positive spectral order statistics. -/
theorem source_ordered_real_spectrum_law_of_point_law
    (n : ℕ → ℕ) (hn : DenseGrowth n) (r : ℕ)
    (Y : ∀ g, G.Moduli g (n g) (fun _ => 0) → PointMeasure ℝ≥0)
    (hY : ∀ g, Measurable (Y g)) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hLaw : LawConverges (fun g => wpProbability G g (n g)) Y Q id) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X (i : Fin r) => (orderedPoint (Y g X) i.val).toReal)
      Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) := by
  have hgeom := pointMeasure_vague_metrizable_secondCountable ℝ≥0
  let : MetrizableSpace (PointMeasure ℝ≥0) := hgeom.1
  let : SecondCountableTopology (PointMeasure ℝ≥0) := hgeom.2
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  apply lawConverges_comp_of_eventually_ae_continuous _ Y Q id
    (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) hprob
    (Eventually.of_forall fun g => (hY g).aemeasurable) aemeasurable_id
    (Measurable.of_eval fun i => ENNReal.measurable_toReal.comp
      (continuous_orderedPoint i.val).measurable) ?_ hLaw
  filter_upwards [quadraticPoisson_ae_orderedPoint_finite Q hQ] with ξ hξ
  apply continuousAt_pi.mpr
  intro i
  change ContinuousAt (fun η : PointMeasure ℝ≥0 => (orderedPoint η i.val).toReal) ξ
  exact (ENNReal.continuousAt_toReal (ne_top_of_lt (hξ i.val))).tendsto.comp
    ((continuous_orderedPoint i.val).tendsto ξ)

/-- The probability of a missing rank tends to zero on the original WP
family. This controls the exceptional samples in the real-valued readout. -/
theorem source_ordered_rank_absence_tendsto_zero
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ)
    (Y : ∀ g, G.Moduli g (n g) (fun _ => 0) → PointMeasure ℝ≥0)
    (hY : ∀ g, Measurable (Y g)) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hLaw : LawConverges (fun g => wpProbability G g (n g)) Y Q id) :
    Tendsto (fun g => wpProbability G g (n g) {X | orderedPoint (Y g X) j = ∞}) atTop (𝓝 0) := by
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hprob
  let μ (i : ℕ) := wpProbability G (i+N) (n (i+N))
  let T (i : ℕ) (X : G.Moduli (i+N) (n (i+N)) (fun _ => 0)) := orderedPoint (Y (i+N) X) j
  let Z (ξ : PointMeasure ℝ≥0) := orderedPoint ξ j
  let (i : ℕ) : IsProbabilityMeasure (μ i) := hN (i+N) (Nat.le_add_left N i)
  have hT (i : ℕ) : AEMeasurable (T i) (μ i) :=
    ((continuous_orderedPoint j).measurable.comp (hY (i+N))).aemeasurable
  have hZ : AEMeasurable Z (Q : Measure (PointMeasure ℝ≥0)) :=
    (continuous_orderedPoint j).measurable.aemeasurable
  have htail : LawConverges μ T Q Z := by
    have h := lawConverges_continuous_map _ _ _ _ hLaw _ (continuous_orderedPoint j)
    exact fun f => (tendsto_add_atTop_iff_nat N).mpr (h f)
  have hd := (lawConverges_iff_tendstoInDistribution μ T Q Z hT hZ).mp htail
  let U : Set ℝ≥0∞ := {∞}
  have hclosed : IsClosed U := isClosed_singleton
  have hbound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hd.tendsto hclosed
  change limsup (fun i => (μ i).map (T i) U) atTop ≤
    (Q : Measure (PointMeasure ℝ≥0)).map Z U at hbound
  simp only [Measure.map_apply_of_aemeasurable (hT _) hclosed.measurableSet,
    Measure.map_apply_of_aemeasurable hZ hclosed.measurableSet] at hbound
  have hfinite : ∀ᵐ ξ ∂(Q : Measure (PointMeasure ℝ≥0)), Z ξ ≠ ∞ := by
    filter_upwards [quadraticPoisson_ae_orderedPoint_finite Q hQ] with ξ hξ
    exact (hξ j).ne
  have hzero : (Q : Measure (PointMeasure ℝ≥0)) (Z ⁻¹' U) = 0 := by
    change (Q : Measure (PointMeasure ℝ≥0)) {ξ | Z ξ = ∞} = 0
    simpa only [not_not] using ae_iff.mp hfinite
  rw [hzero] at hbound
  apply (tendsto_add_atTop_iff_nat N).mp
  exact tendsto_of_le_liminf_of_limsup_le bot_le hbound

/-- Both literal scale choices in (18.7), the same actual strict gap survival,
and each fixed list of real ordered spectral values. M.1 is the explicit
paper premise for the spectral comparison. -/
theorem source_native_dense_spectral_consequences
    {T : MulticurveTopology.{u,v,w,z} G H}
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
    (hG : SourceGraphCertificates W₀) (S₀ : SpectralGeometry H)
    (R₀ : AmbientSpectralRealization A S₀)
    (Slices : ClassicalBorderedSlices W₀) (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => nativeSourceDenseSpectrumPoint W₀ hG S₀ R₀ g (n g)) Q id ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => nativeSourceSpectrumPointAg W₀ hG S₀ R₀ g (n g)) Q id ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun g => wpProbability G g (n g)
          {X | t < supercriticalScale P g (n g) * sourceActualGap W₀ hG g (n g) X})
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
      ∀ r : ℕ,
        LawConverges (fun g => wpProbability G g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (nativeSourceDenseSpectrumPoint W₀ hG S₀ R₀ g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) ∧
        LawConverges (fun g => wpProbability G g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (nativeSourceSpectrumPointAg W₀ hG S₀ R₀ g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) := by
  obtain ⟨Q,hQ,hPS⟩ := source_native_dense_spectral_poisson AC Cuts W₀ hG S₀ R₀ Slices C MI RG hm1 n hn hw
  have hAg := native_source_dense_spectrum_Ag_law_of_PS W₀ hG S₀ R₀ n hn Q hPS
  refine ⟨Q,hQ,hPS,hAg,?_,?_⟩
  · intro t ht
    have h := source_gap_survival_of_Ag_spectrum_readout W₀ hG n (denseGrowth_fast_cusps n hn)
      (fun g => nativeSourceSpectrumPointAg W₀ hG S₀ R₀ g (n g))
      (fun g => native_source_spectrum_point_Ag_measurable W₀ hG S₀ R₀ g (n g))
      (fun g hg hk X s ha hs => native_scaled_gap_gt_iff W₀ hG S₀ R₀ g (n g) hg hk X s ha hs)
      Q hQ hAg t ht
    apply (ENNReal.continuous_ofReal.tendsto _ |>.comp h).congr'
    refine Eventually.of_forall fun g => ?_
    let _ := wpProbability_isFinite G g (n g)
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  · intro r
    exact ⟨source_ordered_real_spectrum_law_of_point_law n hn r _
      (fun g => native_source_dense_spectrum_point_measurable W₀ hG S₀ R₀ g (n g)) Q hQ hPS,
      source_ordered_real_spectrum_law_of_point_law n hn r _
      (fun g => native_source_spectrum_point_Ag_measurable W₀ hG S₀ R₀ g (n g)) Q hQ hAg⟩

end WP.V5.Stage1.PruningCapScoreComparison
