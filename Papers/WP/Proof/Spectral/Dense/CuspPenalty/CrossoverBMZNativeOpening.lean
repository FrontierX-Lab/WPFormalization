import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualO2Cutoff
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverDegreeOnePasting
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.PositiveBMZSelectedTrial
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The original finite-cubic branch uses the independently measured
positive BMZ chart and the actual deterministic O.2 cutoff for each
old sample. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators Classical
universe u v w z

namespace WP.V5.DenseCapCount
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
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative WP.V5.Stage1.FermiCollar.ClassicalTargets

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u,v,w,z} G H)
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenAmbientWPLift W g (n g) X).group)
local notation "OldWP" g:max => G.Moduli g (n g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (n g)

/-- The independently measured positive BMZ chart uses the proved native O.2 cutoff. -/
theorem original_cubic_native_opening_of_bmz (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (BMZ : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)) {L : ℝ} (hL : 0 < L),
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL) :
    OriginalCubicNativeOpening T W Slices n F D := by
  intro M
  obtain ⟨ε,C,hε,hC,hO⟩ := original_actual_finite_degree_one_opening_cutoff
  refine ⟨C,hC,?_⟩
  have hWaist := (crossover_trial_scales_vanish P n hn c hcubic₀ hcubic
    capCircumference capCircumference_pos).2.2.1
  filter_upwards [hWaist.eventually_lt_const hε, crossover_cutoff_size_tendsto.eventually_ge_atTop 3,
    eventually_ge_atTop (1:ℕ)] with g hSmall hK hg
  dsimp only
  let Y := crossoverTileThreshold g+2+capCircumference⁻¹
  have hHeightNonneg : 0 ≤ crossoverTileThreshold g :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hg)) _
  have hY : 1 < Y := by
    change 1 < crossoverTileThreshold g+2+capCircumference⁻¹
    linarith only [hHeightNonneg,inv_nonneg.mpr capCircumference_pos.le]
  intro j o
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow (crossoverCapLength g))]
    with x hx
  let N := j.val+1
  have hK' : 3 ≤ crossoverCutoffSize g := by exact_mod_cast hK
  have hN : 2 ≤ N := by
    have hBand := (crossover_cap_band_size j.property).1
    dsimp [N]
    omega
  let hs : WP.Stable 0 (N+2) := by unfold WP.Stable; omega
  have hxY : x.val 0 * Y ≤ ε :=
    (mul_le_mul_of_nonneg_right (hx 0) (zero_le_one.trans hY.le)).trans hSmall.le
  obtain ⟨realize,hm,hDom,hTransfer⟩ :=
    original_cap_bmz_degree_one_trial_transfer Slices T hN hs F (D N hs) o x
      (BMZ N hs (x.property 0))
  refine ⟨hs,realize,hm,hDom,?_⟩
  filter_upwards [hTransfer] with X hTransport
  intro _hHeight ht _v _hv φ hM hRange _hPeriodic hPlateau
  let t : Common.StrictFiniteTree 0 := ⟨((D N hs).encode X).1,ht⟩
  exact hTransport ht _ _
    (hO t (F.realize t) (x.property 0) hY hxY φ M hM hRange hPlateau)


include Slices MI C₀ in
/-- The exact physical crossover window, selected child law and original
trial thresholds follow from the published positive chart and the
proved deterministic native O.2 opening. -/
theorem original_cubic_wp_moving_prefix_of_bmz_and_native_opening (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W
        (chosenAmbientWPLift W g (n g)) (β g) hs)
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
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL) :
    ∃ Cₑ : ℝ, 0 < Cₑ ∧
      ∀ (r : ℕ) (J : ℕ → ℝ≥0),
        (∀ᶠ g in atTop, supercriticalScale P g (n g) * crossoverTrialThreshold capCircumference Cₑ g ≤ (J g : ℝ)) →
        Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
          ℝ≥0 (nnrealPrefixWindow (J g)) < r}) atTop (𝓝 0) := by
  exact original_cubic_wp_spectral_prefix_of_physical_degree_one_pasting_ae
    T W hG readout Slices MI C₀ n β hn c hcubic₀ hcubic hLabels F D hChoquet₀ hChoquet
    hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC
    (original_cubic_native_opening_of_bmz T W Slices n hn c hcubic₀ hcubic F D BMZ)

include Slices MI C₀ in
/-- The exact physical crossover window, selected child law and original
trial thresholds follow from the published positive chart and the
proved deterministic native O.2 opening. -/
theorem original_cubic_wp_spectral_prefix_of_bmz_and_native_opening (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W
        (chosenAmbientWPLift W g (n g)) (β g) hs)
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
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL) :
    ∀ (r : ℕ) (J : ℝ≥0), 0<J →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow J) < r}) atTop (𝓝 0) := by
  obtain ⟨Cₑ,hE,hMoving⟩ := original_cubic_wp_moving_prefix_of_bmz_and_native_opening
    T W hG readout Slices MI C₀ n β hn c hcubic₀ hcubic hLabels F D hChoquet₀ hChoquet
    hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC BMZ
  intro r J hJ
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  exact hMoving r (fun _ => J) ((crossover_centered_trial_budgets P n hn c hcubic₀ hcubic
    capCircumference 0 Cₑ capCircumference_pos le_rfl hE r J hJ').mono
      (fun g h => h.2.2.2.2.1))

include MI in
/-- The original finite-cubic physical bad-cap count has relative mean
at most the N.2 failure, height failure and exact quadratic opening errors. -/
theorem original_cubic_p4_physical_bad_cap_window (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W
        (chosenAmbientWPLift W g (n g)) (β g) hs)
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
      ClassicalPositiveBMZChart (Slices.typeSource 0 (N+2) hs) hL) :
    ∃ Cₐ Cₑ Cₙ Cₒ : ℝ, 0≤Cₐ ∧ 0<Cₑ ∧ 0≤Cₙ ∧ 0<Cₒ ∧
      let p (g : ℕ) := Cₙ*((crossoverCutoffSize g:ℝ)^(-1/6:ℝ) * Real.log (crossoverCutoffSize g:ℝ))
      let rate (g : ℕ) := ENNReal.ofReal
        (p g+Cₒ/(crossoverTileThreshold g)^2+(crossoverCapLength g)^2/16)
      Tendsto rate atTop (𝓝 0) ∧ ∀ᶠ g in atTop,
        let L := crossoverCapLength g
        let K : ℝ := crossoverCutoffSize g
        let H₀ := crossoverTileThreshold g
        let Y := H₀+2+capCircumference⁻¹
        let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
        let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y))
        let J := ↥(crossoverCapBand g)
        let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
        let lift := chosenAmbientWPLift W g (n g)
        ∃ C : ∀ j : J, ∀ o : O j, OriginalCapChildFamilyAtLift T (hc := hc) L lift (β g) o,
          (∀ j o, PointwiseReindexedFamilyAtLift A hc lift (β g) (T.cut o.val) L
            W Slices (T.cut_stable o.val) (C j o)) ∧
          let B (X : OldWP g) :=
            ∑ j : J, ((nativeRejectedCapCandidatesAtLift A hc T L X (j.val+2) lift (β g)
              (C j) (fun o x => physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
                (originalCapOrbitChild T o) x a e)).card : ℝ≥0∞)
          AEMeasurable B (μ g) ∧
          (∫⁻ X, B X ∂(μ g)) ≤ rate g * ∫⁻ X, (originalCrossoverCapCount H X:ℝ≥0∞) ∂(μ g) := by
  have hNative := original_cubic_native_opening_of_bmz T W Slices n hn c hcubic₀ hcubic F D BMZ
  obtain ⟨Cₐ,Cₑ,Cₙ,hA,hE,hN,hChart⟩ := original_cubic_physical_opening_chart_of_native
    T W Slices MI n F D hChoquet₀ hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC hNative
  obtain ⟨Cₒ,hCₒ,hBound⟩ := exists_original_crossover_marked_bad_mean_from_degree_one_opening_ae
    Slices T MI n hn β hLabels
  refine ⟨Cₐ,Cₑ,Cₙ,Cₒ,hA,hE,hN,hCₒ,
    original_cubic_screen_error_tendsto_zero P n hn c hcubic₀ hcubic Cₙ Cₒ capCircumference capCircumference_pos,?_⟩
  have hHlim : Tendsto crossoverTileThreshold atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hChart,hBound,hHlim.eventually_ge_atTop 2,
    crossover_cutoff_size_tendsto.eventually_ge_atTop 3,
    eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hChart hBound hh hK hg hn₂
  dsimp only at hChart hBound ⊢
  let L := crossoverCapLength g
  let K : ℝ := crossoverCutoffSize g
  let H₀ := crossoverTileThreshold g
  let Y := H₀+2+capCircumference⁻¹
  let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
  let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y))
  let J := ↥(crossoverCapBand g)
  let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
  let p := Cₙ*(K^(-1/6:ℝ)*Real.log K)
  let FBad (j : J) (o : O j) (x : PositiveLengths 1) :=
    physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
      (originalCapOrbitChild T o) x a e
  have hK₃ : 3 ≤ K := hK
  have hp : 0 ≤ p := mul_nonneg hN (mul_nonneg (Real.rpow_nonneg (by linarith only [hK₃]) _)
    (Real.log_nonneg (by linarith only [hK₃])))
  obtain ⟨C,hC,hMean⟩ := hBound
  choose E N hMeas hInv hSub hGap hMeasN hInvN hNull using fun (j : J) (o : O j) =>
    original_cap_joint_wp_opening_bad_cover_with_null_error Slices T (by omega : 1 ≤ g) o
      (positiveWaistWindowMeasure L) UpperHalfPlane.I a e hChoquet
  have hDom := hMean E p H₀ hp hh hMeas hInv (fun j o => by
    filter_upwards [hChart j o,hNull j o] with x hChart hZero
    obtain ⟨B,hs,V,R,D,realize,oldBad,hM,hLaw,hOld,hOpening⟩ := hChart
    have hBand := crossover_cap_band_size j.property
    have hRate := (crossover_resistance_budgets_on_band (crossoverCutoffSize g) (j.val+2)
      (by exact_mod_cast hK) hBand.1 hBand.2).2.2.1
    have hOld' : wpProbability G 0 (j.val+1+2) oldBad ≤ ENNReal.ofReal p :=
      hOld.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRate hN))
    refine ⟨B,hs,V,R,D,realize,oldBad,hM,hLaw,hOld',?_⟩
    have hAE : E j o x =ᵐ[G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
        ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
        ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o))] FBad j o x :=
      ae_eq_set.mpr ⟨measure_mono_null (hGap j o x) hZero,by
        rw [sdiff_eq_empty.mpr (hSub j o x),measure_empty]⟩
    have hMap : Measurable (realize ∘ D.encode) := hM.comp D.measurable_encode
    have hPres : Measure.QuasiMeasurePreserving (realize ∘ D.encode) (wpProbability G 0 (j.val+1+2))
        (G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
          ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
          ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o))) := by
      refine ⟨hMap,?_⟩
      rw [wpProbability,Measure.map_smul _ hMap.aemeasurable,←Measure.map_map hM D.measurable_encode,
        D.labelled_pushforward,Measure.map_smul _ hM.aemeasurable]
      exact (Measure.absolutelyContinuous_of_le hLaw).smul_left _
    filter_upwards [hOpening,hPres.ae hAE.mem_iff] with X hX hEq
    exact fun h => hX (hEq.mp h))
  have hSum : (fun X : OldWP g => ∑ j : J, originalMarkedBadCapCount T Slices L (β g) (C j) (E j) X) =
      fun X => ∑ j : J, ((nativeRejectedCapCandidates A hc T (β g) L X (j.val+2)
        (C j) (E j)).card : ℝ≥0∞) := by
    funext X
    exact Finset.sum_congr rfl (fun j _ => original_marked_bad_count_eq_native_rejects A hc T (β g)
      L X Slices (j.val+2) (C j) (E j))
  rw [hSum] at hDom
  have hStable : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hEq := original_native_marked_bad_count_ae_eq A hc T (β g) Slices (fun j : J => j.val+2)
    (fun _ => L) hg hn₂ hStable (hLabels g hStable) C FBad E N hC hSub hGap hMeasN hInvN hNull
  exact ⟨C,hC,hDom.1.aemeasurable.congr hEq.symm,(lintegral_congr_ae hEq).trans_le hDom.2⟩

end WP.V5.DenseCapCount
