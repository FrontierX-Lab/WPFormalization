import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumLimit
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceGap
import Papers.WP.Proof.Probability.PoissonVoidProbability

/-! The actual gap survival formula as a consequence of the dense spectral law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts
open WP.V5.Stage1.PruningScoreLawTransfer WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.ActualSourceNoncompact
open scoped NNReal ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (R : SpectralClassicalRegularity W hGraph)

private lemma sourceDenseSpectrumPointAg_measurable (g n : ℕ) :
    Measurable (sourceDenseSpectrumPointAg W hGraph R g n) :=
  (pointMeasureDilation_continuous_fixed _).measurable.comp
    (sourceDenseSpectrumPoint_measurable W hGraph R g n)

private lemma scaled_gap_gt_iff (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0)
    (ha : 0 < supercriticalScale P g n) (ht : (t : ℝ) / supercriticalScale P g n < 1 / 4) :
    (t : ℝ) < supercriticalScale P g n * sourceActualGap W hGraph g n X ↔
      (sourceDenseSpectrumPointAg W hGraph R g n X).count ℝ≥0 (nnrealPrefixWindow t) = 0 := by
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  let F := literalFamily W hGraph g n hs
  let Ξ := actualLowPoint F (R.lowCounting g n hs) X
  have hactual : firstGap Ξ =
      sourceActualGap W hGraph g n X := by
    rw [sourceActualGap, dite_eq_left hs]
    exact WP.V5.Stage1.CriticalActualGap.firstGap_actual_measure
      (F.lift X).group (F.graph X) (R.lowCounting g n hs X)
      (actual_source_cusp_not_compact W g n hs X (by omega))
  rw [sourceDenseSpectrumPointAg_eq_source W hGraph R g n hg hn X hs, ← hactual,
    mul_comm (supercriticalScale P g n), ← div_lt_iff₀ ha]
  rw [WP.V5.Stage1.ModelGap.firstGap_gt_iff_prefix_void Ξ _ ht]
  have hscale : Measurable (scaleEnergy (supercriticalScale P g n)
      (supercriticalScale_nonnegative P g n)) :=
    (measurable_const.mul measurable_subtype_coe).subtype_mk
  have he : (scaleEnergy (supercriticalScale P g n) (supercriticalScale_nonnegative P g n)) ⁻¹'
      Iic t = {z : ActualOperator.LowEnergy | z.val ≤ (t : ℝ) / supercriticalScale P g n} := by
    ext z
    change (⟨supercriticalScale P g n * z.val, _⟩ : ℝ≥0) ≤ t ↔ _
    rw [← NNReal.coe_le_coe]
    change supercriticalScale P g n * z.val ≤ (t : ℝ) ↔ _
    rw [mul_comm, ← le_div_iff₀ ha]
    rfl
  have hm : (actualScaledPoint F P g n (R.scaledCounting g n hs) X).toMeasure (Iic t) =
      Ξ.toMeasure {z : ActualOperator.LowEnergy | z.val ≤ (t : ℝ) / supercriticalScale P g n} := by
    change ((actualLowVariable F X).map (scaleEnergy (supercriticalScale P g n)
      (supercriticalScale_nonnegative P g n))) (Iic t) = _
    rw [Measure.map_apply hscale measurableSet_Iic, he]
    rfl
  rw [← hm, ← show (nnrealPrefixWindow t).carrier = Iic t from rfl,
    PointMeasure.count_spec, Nat.cast_eq_zero]

/-- Transfer of the point-process law to the actual gap survival event from
the same-sample void identity below the continuous-spectrum threshold. -/
theorem source_gap_survival_of_Ag_spectrum_readout
    (n : ℕ → ℕ) (hfast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (Y : ∀ g, G.Moduli g (n g) (fun _ => 0) → PointMeasure ℝ≥0)
    (hY : ∀ g, Measurable (Y g))
    (hVoid : ∀ g, 1 ≤ g → 2 ≤ n g → ∀ (X : G.Moduli g (n g) (fun _ => 0)) (t : ℝ≥0),
      0 < supercriticalScale P g (n g) → (t : ℝ) / supercriticalScale P g (n g) < 1/4 →
      ((t : ℝ) < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X ↔
        (Y g X).count ℝ≥0 (nnrealPrefixWindow t) = 0))
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hlaw : LawConverges (fun g => wpProbability G g (n g))
      Y Q id)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X})
      atTop (𝓝 (Real.exp (-t^2))) := by
  let u : ℝ≥0 := ⟨t, ht⟩
  let B : Fin 1 → RelCompactBorelWindow ℝ≥0 := fun _ => nnrealPrefixWindow u
  let μ := fun g => wpProbability G g (n g)
  have hn₂ := WP.Spectral.fast_cusps_eventually_two n hfast
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    (hn₂.mono (fun g h => by omega))
  have hprefix := prefix_vector_law_of_point_law μ Y hprob
    (Eventually.of_forall (fun g => (hY g).aemeasurable)) Q
    (fun s => poisson_pointMeasure_no_atom_at quadraticLengthIntensity Q hQ s (measure_singleton s))
    hlaw (fun _ : Fin 1 => u)
  have htarget := hQ 1 B (fun i j hne => (hne (Subsingleton.elim i j)).elim)
  let Z := fun g X => windowCountVector ℝ≥0 B (Y g X)
  let rates := windowRates ℝ≥0 quadraticLengthIntensity B
  have hcounts : LawConverges μ Z (productPoissonMeasure rates) id := by
    intro f
    have hh := hprefix f
    change Tendsto (fun g => ∫ x, f (Z g x) ∂μ g) atTop
      (𝓝 (∫ x, f (windowCountVector ℝ≥0 B x) ∂(Q : Measure _))) at hh
    have he := integral_map htarget.aemeasurable f.continuous.aestronglyMeasurable
    rw [htarget.map_eq] at he
    rw [← he] at hh
    exact hh
  have hmeas : ∀ᶠ g in atTop, Measurable (Z g) := Eventually.of_forall fun g =>
    (Measurable.of_eval (fun i => pointMeasure_vague_count_measurable (B i))).comp (hY g)
  have hv := poisson_void_probability_tendsto μ Z rates hmeas hcounts (0 : Fin 1)
  have hr : (rates (0 : Fin 1) : ℝ) = t^2 := by
    change ((quadraticLengthIntensity (Iic u)).toNNReal : ℝ) = t^2
    rw [quadraticLengthIntensity_Iic]
    change (ENNReal.ofReal (t^2)).toReal = t^2
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  rw [hr] at hv
  apply hv.congr'
  have hp : 0 < physicalP := by unfold physicalP; positivity
  have hA := (actual_scale_quotient_tendsto P n hn₂).eventually_const_lt
    (show physicalP / 2 < physicalP by linarith)
  have hS := (tendsto_atTop.1 (denseS_tendsto_atTop P n hfast)) (8 * t / physicalP + 1)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hn₂, hA, hS] with g hg hng hq hs
  have hs₀ := (dense_parameters_positive P g (n g) hg hng).2.2.2.2
  have hs₁ := (lt_div_iff₀ hs₀).mp hq
  have hh : 4 * t < supercriticalScale P g (n g) := by
    have hs₂ : 8 * t < physicalP * denseS P g (n g) := by
      have hd : 8 * t / physicalP < denseS P g (n g) := by linarith
      simpa only [mul_comm physicalP] using (div_lt_iff₀ hp).mp hd
    nlinarith only [hs₁, hs₂]
  have ha : 0 < supercriticalScale P g (n g) := by linarith
  have hthreshold : t / supercriticalScale P g (n g) < 1/4 := by
    apply (div_lt_iff₀ ha).2
    linarith
  congr 1
  ext X
  exact (hVoid g hg hng X u ha hthreshold).symm

/-- On the actual A_g scale, the point-process law gives the gap survival
law in both the bounded-density and dense regimes. -/
theorem source_gap_survival_of_Ag_spectrum_law
    (n : ℕ → ℕ) (hfast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hlaw : LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPointAg W hGraph R g (n g)) Q id)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X})
      atTop (𝓝 (Real.exp (-t^2))) := by
  exact source_gap_survival_of_Ag_spectrum_readout W hGraph n hfast
    (fun g => sourceDenseSpectrumPointAg W hGraph R g (n g))
    (fun g => sourceDenseSpectrumPointAg_measurable W hGraph R g (n g))
    (fun g hg hn X t ha ht => scaled_gap_gt_iff W hGraph R g (n g) hg hn X t ha ht)
    Q hQ hlaw t ht

/-- Under the genuine dense spectral law, the true noncompact source gap at
normalization A_g has the survival probability of Theorem 18.3. -/
theorem source_dense_gap_survival_of_spectrum_law
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hlaw : LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPoint W hGraph R g (n g)) Q id)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X})
      atTop (𝓝 (Real.exp (-t^2))) := by
  have hfast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hn
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hg₀ : 0 ≤ (g : ℝ) := by positivity
    have hle : Real.sqrt (g : ℝ) ≤ g := by
      have hsq : (g : ℝ) ≤ (g : ℝ)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hg') hg₀]
      simpa only [Real.sqrt_sq hg₀] using Real.sqrt_le_sqrt hsq
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith))
      hle
  exact source_gap_survival_of_Ag_spectrum_law W hGraph R n hfast Q hQ
    (lawConverges_sourceDenseSpectrumPointAg_of_PS W hGraph R n hn Q hlaw) t ht

end WP.V5.Stage1.PruningCapScoreComparison
