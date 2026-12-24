import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NativeDenseCollapseMain

/-! The two printed logarithmic powers on the actual finite-cubic
centered trial window and on the original positive spectral rank. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP.V5.AmbientSpectral WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix WP.V5.DenseShifts WP.V5.DenseGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.CuspOpening WP.Geometry.HyperbolicThin WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.DenseScales WP.V5.EndpointWaists WP.V5.RawFibre
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative WP.V5.Stage1.FermiCollar.ClassicalTargets

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u,v,w,z} G H)
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (Slices : ClassicalBorderedSlices W)
  (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T)

open WP.V5.DensePositiveMoments WP.V5.Spectral.UniformCusps

/-- The precise unscaled trial threshold has the two printed powers
after multiplying by the actual microscopic scale. -/
theorem crossover_trial_threshold_two_powers (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c) (hCubic : Tendsto (fun g => (n g : ℝ) / (g : ℝ)^3) atTop (𝓝 c))
    (b Cₑ : ℝ) (hb : 0 < b) (hE : 0 < Cₑ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      denseS P g (n g) * crossoverTrialThreshold b Cₑ g ≤
        C * (Real.log (g : ℝ) ^ (-1/5 : ℝ) + Real.log (g : ℝ) ^ (-1/10 : ℝ)) := by
  obtain ⟨C,hC,hPowers⟩ := crossover_trial_energy_powers P n hn c hc hCubic b hb
  refine ⟨(2*Cₑ/Real.pi)*C, by positivity, ?_⟩
  filter_upwards [hPowers] with g hg
  have hEq : denseS P g (n g) * crossoverTrialThreshold b Cₑ g =
      (2*Cₑ/Real.pi) * (denseS P g (n g)/(crossoverCutoffSize g : ℝ) *
        ((Real.log (crossoverCutoffSize g : ℝ))⁻¹ +
          crossoverCapLength g ^ 2 * (crossoverTileThreshold g + 2 + b⁻¹))) := by
    unfold crossoverTrialThreshold
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hEq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hg.2.1 (by positivity)

private theorem native_rank_scaled_le_of_prefix (g n k : ℕ)
    (X : G.Moduli g n (fun _ => 0)) (hA : 0 < supercriticalScale P g n) (t : ℝ≥0)
    (hCount : k < (nativeSourceSpectrumPointAg W hG S R g n X).count ℝ≥0 (nnrealPrefixWindow t)) :
    supercriticalScale P g n * nativeDensePositiveQuarterRank W hG S R g n k X ≤ (t : ℝ) := by
  have hOrd := (orderedPoint_le_iff _ _ _).mpr hCount
  rw [nativeDensePositiveQuarterRank,ite_eq_left hA,mul_div_cancel₀ _ hA.ne',← ENNReal.coe_toReal]
  exact ENNReal.toReal_mono ENNReal.coe_ne_top ((min_le_right _ _).trans hOrd)

/-- The moving-threshold spectral event is Borel on the original WP sample. -/
theorem original_native_dense_rank_tail_measurable (g n k : ℕ) (s : ℝ) :
    MeasurableSet {X : G.Moduli g n (fun _ => 0) |
      s < denseS P g n * nativeDensePositiveQuarterRank W hG S R g n k X} := by
  let f := nativeDensePositiveQuarterRank W hG S R g n k
  have hPoint := native_source_spectrum_point_Ag_measurable W hG S R g n
  have hCapped : Measurable (fun X =>
      min (sourceDenseQuarterCap (P := P) g n : ℝ≥0∞)
        (orderedPoint (nativeSourceSpectrumPointAg W hG S R g n X) k)) :=
    measurable_const.min ((continuous_orderedPoint k).measurable.comp hPoint)
  have hf : Measurable f := by
    by_cases hA : 0 < supercriticalScale P g n
    · have h : f = fun X =>
          (min (sourceDenseQuarterCap (P := P) g n : ℝ≥0∞)
            (orderedPoint (nativeSourceSpectrumPointAg W hG S R g n X) k)).toReal /
              supercriticalScale P g n :=
        funext fun _ => by simp only [f,nativeDensePositiveQuarterRank,ite_eq_left hA]
      rw [h]
      exact (ENNReal.measurable_toReal.comp hCapped).div measurable_const
    · have h : f = fun _ => (1 : ℝ)/4 :=
        funext fun _ => by simp only [f,nativeDensePositiveQuarterRank,ite_eq_right hA]
      rw [h]
      exact measurable_const
  exact measurableSet_lt measurable_const (measurable_const.mul hf)

include Slices MI C₀ in
/-- The original finite-cubic spectral inequality at the explicit moving
trial scale and therefore at the sum of the two printed logarithmic powers. -/
theorem original_native_cubic_rank_quantitative
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet₀ : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hChoquet : ∀ (ι : Type) [Countable ι] (m : Measure (ι → ℝ)) (U : Set (ι → ℝ)),
      AnalyticSet U → NullMeasurableSet U m)
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison)
    (hBC : ClassicalBCOldRootDelaunay)
    (BMZ : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)) {L : ℝ} (hL : 0 < L),
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (c : ℝ) (hcRatio : 0 < c)
    (hCubic : Tendsto (fun g => (n g : ℝ) / (g : ℝ)^3) atTop (𝓝 c)) :
    ∃ Cₑ C : ℝ, 0 < Cₑ ∧ 0 < C ∧
      let rate (g : ℕ) := Real.log (g : ℝ) ^ (-1/5 : ℝ) + Real.log (g : ℝ) ^ (-1/10 : ℝ)
      (∀ᶠ g in atTop, denseS P g (n g) * crossoverTrialThreshold capCircumference Cₑ g ≤ C * rate g) ∧
      ∀ k : ℕ,
        Tendsto (fun g => wpProbability G g (n g) {X |
          denseS P g (n g) * crossoverTrialThreshold capCircumference Cₑ g <
            denseS P g (n g) * nativeDensePositiveQuarterRank W hG S R g (n g) k X})
          atTop (𝓝 0) ∧
        Tendsto (fun g => wpProbability G g (n g) {X |
          C * rate g < denseS P g (n g) * nativeDensePositiveQuarterRank W hG S R g (n g) k X})
          atTop (𝓝 0) := by
  let n' (g : ℕ) := if WP.Stable g (n g) then n g else 3
  have hStable (g : ℕ) : WP.Stable g (n' g) := by
    dsimp only [n']
    split_ifs with hs
    · exact hs
    · unfold WP.Stable
      omega
  have hSame : ∀ᶠ g in atTop, n g = n' g := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact (ite_eq_left hs).symm
  have hn' : DenseGrowth n' := hn.congr' (hSame.mono fun g hg => by rw [hg])
  have hCubic' : Tendsto (fun g => (n' g : ℝ) / (g : ℝ)^3) atTop (𝓝 c) :=
    hCubic.congr' (hSame.mono fun g hg => by rw [hg])
  let β := fun g => sourceCuspEquiv W g (n' g) (hStable g)
  have hLabels : ∀ g (hs : WP.Stable g (n' g)), SourceLabelsAgree A hc (β g) W hs := by
    intro g hs
    exact sourceCuspEquiv_labels W g (n' g) (hStable g)
  obtain ⟨Cₑ,hE,hMoving⟩ := original_cubic_wp_moving_prefix_of_bmz_and_native_opening T W hG
    (nativeP2SpectrumReadout W hG S R) Slices MI C₀ n' β hn' c hcRatio hCubic' hLabels
    F D hChoquet₀ hChoquet hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC BMZ
  obtain ⟨C,hC,hPowers⟩ := crossover_trial_threshold_two_powers (P := P) n hn c hcRatio hCubic
    capCircumference Cₑ capCircumference_pos hE
  refine ⟨Cₑ,C,hE,hC,hPowers,?_⟩
  intro k
  let t := crossoverTrialThreshold capCircumference Cₑ
  let J (p : ℕ → ℕ) (g : ℕ) := Real.toNNReal (supercriticalScale P g (p g) * t g)
  have hPos : ∀ᶠ g in atTop, 0 < t g := by
    exact (crossover_centered_trial_budgets P n hn c hcRatio hCubic capCircumference 0 Cₑ
      capCircumference_pos le_rfl hE (k+1) 1 zero_lt_one).mono fun g h => h.2.2.1
  have hGate : ∀ᶠ g in atTop, supercriticalScale P g (n' g) * t g ≤ (J n' g : ℝ) := by
    filter_upwards [hPos] with g hg
    rw [show (J n' g : ℝ) = _ from
      Real.coe_toNNReal _ (mul_nonneg (supercriticalScale_nonnegative P g (n' g)) hg.le)]
  let Q (p : ℕ → ℕ) (g : ℕ) := {X : G.Moduli g (p g) (fun _ => 0) |
    (nativeSourceSpectrumPointAg W hG S R g (p g) X).count ℝ≥0 (nnrealPrefixWindow (J p g)) < k+1}
  have hR : Tendsto (fun g => (wpProbability G g (n g)).real (Q n g)) atTop (𝓝 0) := by
    have hM : Tendsto (fun g => (wpProbability G g (n' g)).real (Q n' g)) atTop (𝓝 0) :=
      hMoving (k+1) (J n') hGate
    apply hM.congr'
    filter_upwards [hSame] with g hg
    let f (m : ℕ) := (wpProbability G g m).real {X |
      (nativeSourceSpectrumPointAg W hG S R g m X).count ℝ≥0
        (nnrealPrefixWindow (Real.toNNReal (supercriticalScale P g m * t g))) < k+1}
    change f (n' g) = f (n g)
    rw [← hg]
  have hProb : Tendsto (fun g => wpProbability G g (n g) (Q n g)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hR
    rw [ENNReal.ofReal_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun g => by
      let := wpProbability_isFinite G g (n g)
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hTrial : Tendsto (fun g => wpProbability G g (n g) {X |
      denseS P g (n g) * t g <
        denseS P g (n g) * nativeDensePositiveQuarterRank W hG S R g (n g) k X})
      atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro u hu
    filter_upwards [hProb.eventually_lt_const hu,hPos,eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hSmall ht hg hng
    have hS := (dense_parameters_positive P g (n g) hg hng).2.2.2.2
    have hA : 0 < supercriticalScale P g (n g) := by
      unfold supercriticalScale physicalP
      exact mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos (pantsScale_positive g (n g) hg hng)
        (dense_parameters_positive P g (n g) hg hng).2.2.2.1))
    refine (measure_mono ?_).trans hSmall.le
    intro X hX
    change (nativeSourceSpectrumPointAg W hG S R g (n g) X).count ℝ≥0
      (nnrealPrefixWindow (J n g)) < k+1
    by_contra! hBound
    have hRank := native_rank_scaled_le_of_prefix W hG S R g (n g) k X hA (J n g) hBound
    rw [show (J n g : ℝ) = _ from Real.coe_toNNReal _ (mul_nonneg hA.le ht.le)] at hRank
    exact hX.not_ge (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hRank hA) hS.le)
  refine ⟨hTrial,?_⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro u hu
  filter_upwards [hTrial.eventually_lt_const hu,hPowers] with g hSmall hPower
  exact (measure_mono (fun X hX => hPower.trans_lt hX)).trans hSmall.le

end WP.V5.DenseCapCount
