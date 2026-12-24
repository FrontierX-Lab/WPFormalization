import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NativeFiniteCollapseSpectrum
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NativeFinitePunctureGenusBound

/-! The native complete positive spectrum in both conclusions of
Theorem 18.1, through all three original density regimes. -/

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

/-- The one-quarter convention applied to the exact native A-scaled
ordered point measure on the original sample. -/
def nativeDensePositiveQuarterRank (g n k : ℕ) (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  if 0 < supercriticalScale P g n then
    (min (sourceDenseQuarterCap (P := P) g n : ℝ≥0∞)
      (orderedPoint (nativeSourceSpectrumPointAg W hG S R g n X) k)).toReal /
        supercriticalScale P g n
  else 1/4

/-- The native capped rank uses exactly the previous original order
statistic whenever the earlier spectral packaging is also supplied. -/
theorem native_dense_positive_quarter_rank_eq (Reg : SpectralClassicalRegularity W hG)
    (g n k : ℕ) (X : G.Moduli g n (fun _ => 0)) :
    nativeDensePositiveQuarterRank W hG S R g n k X = sourceDensePositiveQuarterRank W hG Reg g n k X := by
  unfold nativeDensePositiveQuarterRank sourceDensePositiveQuarterRank
  rw [native_source_spectrum_point_Ag_eq W hG S R Reg g n X]
  rfl

include Slices MI C₀ in
/-- Theorem 18.1 for the complete original positive subquarter spectrum,
with convergence of every capped rank and vanishing mass on every vague
compact. The individual source cutoffs and spectra refer to one sample. -/
theorem original_theorem_18_1_native_dense_spectral_collapse
    (hClassical : FinitePunctureNegativeFormBound W hG)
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
    (n : ℕ → ℕ) (hw : CollapseWindow n) :
    (∀ (k : ℕ) (e : ℝ), 0 < e → Tendsto (fun g => wpProbability G g (n g)
      {X | e < |supercriticalScale P g (n g) * nativeDensePositiveQuarterRank W hG S R g (n g) k X|})
      atTop (𝓝 0)) ∧
    (∀ K : Set (PointMeasure ℝ≥0), IsCompact K → Tendsto (fun g => wpProbability G g (n g)
      {X | nativeSourceSpectrumPointAg W hG S R g (n g) X ∈ K}) atTop (𝓝 0)) := by
  let shortfall (p : ℕ → ℕ) (j : ℕ) (t : ℝ≥0) (g : ℕ) : ℝ≥0∞ :=
    wpProbability G g (p g) {X | (nativeSourceSpectrumPointAg W hG S R g (p g) X).count
      ℝ≥0 (nnrealPrefixWindow t) < j}
  have hn := collapseWindow_denseGrowth n hw
  have hPrefix (j : ℕ) (t : ℝ≥0) (ht : 0 < t) : Tendsto (shortfall n j t) atTop (𝓝 0) := by
    have hFinite (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) (c : ℝ) (hc : 0 ≤ c)
        (hr : Tendsto (fun k => (n (a k) : ℝ) / (a k : ℝ)^3) atTop (𝓝 c)) :
        Tendsto (shortfall n j t ∘ a) atTop (𝓝 0) := by
      obtain ⟨p,hSame,hwp,hrp⟩ := exists_collapse_cusp_sequence_extension n a hw ha c hc hr
      have hP := original_native_finite_cubic_ratio_prefix T W hG Slices S R MI C₀
        F D hChoquet₀ hChoquet hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC BMZ
        p hwp c hc hrp j t ht
      have hENN := (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp hP
      rw [ENNReal.ofReal_zero] at hENN
      have hLim : Tendsto (shortfall p j t) atTop (𝓝 0) := by
        apply hENN.congr'
        exact Eventually.of_forall fun g => by
          let := wpProbability_isFinite G g (p g)
          change ENNReal.ofReal ((shortfall p j t g).toReal) = shortfall p j t g
          exact ENNReal.ofReal_toReal (measure_ne_top _ _)
      apply (hLim.comp ha).congr'
      exact Eventually.of_forall fun k => by
        let f (m : ℕ) := wpProbability G (a k) m
          {X | (nativeSourceSpectrumPointAg W hG S R (a k) m X).count ℝ≥0
            (nnrealPrefixWindow t) < j}
        change f (p (a k)) = f (n (a k))
        rw [hSame k]
    apply dense_collapse_three_subsequence_cases n (shortfall n j t)
    · intro a ha hZero
      exact hFinite a ha 0 le_rfl hZero
    · intro a ha c hc hr
      exact hFinite a ha c hc.le hr
    · intro a ha hSuper
      obtain ⟨p,hSame,hn',hp⟩ := exists_supercubic_cusp_sequence_extension n hn a hSuper
      have he := source_native_supercubic_scaled_levels_collapse W hG S R hClassical p hn' hp j t ht
      apply tendsto_const_nhds.congr'
      filter_upwards [ha.eventually he] with k hk
      rw [hSame k] at hk
      change 0 = shortfall n j t (a k)
      dsimp only [shortfall]
      have hEmpty : {X : G.Moduli (a k) (n (a k)) (fun _ => 0) |
          (nativeSourceSpectrumPointAg W hG S R (a k) (n (a k)) X).count ℝ≥0
            (nnrealPrefixWindow t) < j} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro X hX
        exact (not_lt_of_ge (hk X)) hX
      rw [hEmpty,measure_empty]
  refine ⟨?_,?_⟩
  · intro k e he
    let t := Real.toNNReal e
    have ht : 0 < t := Real.toNNReal_pos.mpr he
    have hE : (t : ℝ) = e := Real.coe_toNNReal _ he.le
    apply ENNReal.tendsto_nhds_zero.mpr
    intro u hu
    filter_upwards [(hPrefix (k+1) t ht).eventually_lt_const hu,
      eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hSmall hg hng
    have hA : 0 < supercriticalScale P g (n g) := by
      unfold supercriticalScale physicalP
      exact mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos (pantsScale_positive g (n g) hg hng)
        (dense_parameters_positive P g (n g) hg hng).2.2.2.1))
    refine (measure_mono ?_).trans hSmall.le
    intro X hX
    let ξ := nativeSourceSpectrumPointAg W hG S R g (n g) X
    let cap : ℝ≥0∞ := sourceDenseQuarterCap (P := P) g (n g)
    change e < |supercriticalScale P g (n g) *
      nativeDensePositiveQuarterRank W hG S R g (n g) k X| at hX
    have hScale : supercriticalScale P g (n g) * nativeDensePositiveQuarterRank W hG S R g (n g) k X =
        (min cap (orderedPoint ξ k)).toReal := by
      rw [nativeDensePositiveQuarterRank,ite_eq_left hA,mul_div_cancel₀ _ hA.ne']
    rw [hScale,abs_of_nonneg ENNReal.toReal_nonneg,←hE] at hX
    change ξ.count ℝ≥0 (nnrealPrefixWindow t) < k+1
    by_contra! hEnough
    have hBound := (orderedPoint_le_iff ξ k t).mpr hEnough
    exact hX.not_ge (by simpa only [ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top ((min_le_right _ _).trans hBound))
  · intro K hK
    obtain ⟨j,hj⟩ := exists_unit_prefix_count_bound_on_compact K hK
    apply ENNReal.tendsto_nhds_zero.mpr
    intro u hu
    filter_upwards [(hPrefix j 1 zero_lt_one).eventually_lt_const hu] with g hSmall
    have hSubset : {X : G.Moduli g (n g) (fun _ => 0) |
        nativeSourceSpectrumPointAg W hG S R g (n g) X ∈ K} ⊆
        {X | (nativeSourceSpectrumPointAg W hG S R g (n g) X).count ℝ≥0
          (nnrealPrefixWindow 1) < j} := fun X hX => hj _ hX
    exact (measure_mono hSubset).trans hSmall.le

end WP.V5.DenseCapCount
