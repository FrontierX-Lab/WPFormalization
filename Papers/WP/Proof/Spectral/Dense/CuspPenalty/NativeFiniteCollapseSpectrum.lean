import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CollapseMain

/-! The two cutoff branches of the dense collapse on the complete
native positive subquarter spectrum of the same WP sample. -/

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

include Slices MI C₀ in
/-- If the original cubic ratio has a finite limit, the subcubic and
finite-cubic cutoff proofs give the fixed-rank shortfall limit on the
complete native A-scaled spectrum. -/
theorem original_native_finite_cubic_ratio_prefix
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
    (p : ℕ → ℕ) (hp : CollapseWindow p) (c : ℝ) (hcNonneg : 0 ≤ c)
    (hcRatio : Tendsto (fun g => (p g : ℝ) / (g : ℝ)^3) atTop (𝓝 c))
    (r : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun g => (wpProbability G g (p g)).real
      {X | (nativeSourceSpectrumPointAg W hG S R g (p g) X).count ℝ≥0
        (nnrealPrefixWindow t) < r}) atTop (𝓝 0) := by
  let p' (g : ℕ) := if WP.Stable g (p g) then p g else 3
  have hSt (g : ℕ) : WP.Stable g (p' g) := by
    dsimp only [p']
    split_ifs with hs
    · exact hs
    · unfold WP.Stable
      omega
  have hAgree : ∀ᶠ g in atTop, p g = p' g := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (p g) := by unfold WP.Stable; omega
    exact (ite_eq_left hs).symm
  have hw' : CollapseWindow p' := hp.congr' (hAgree.mono fun g hg => by simp only [hg])
  have hr' : Tendsto (fun g => (p' g:ℝ)/(g:ℝ)^3) atTop (𝓝 c) :=
    hcRatio.congr' (hAgree.mono fun g hg => by simp only [hg])
  let β := fun g => sourceCuspEquiv W g (p' g) (hSt g)
  have hLabels : ∀ g (hs : WP.Stable g (p' g)), SourceLabelsAgree A hc (β g) W hs := by
    intro g hs
    exact sourceCuspEquiv_labels W g (p' g) (hSt g)
  have hDense := collapseWindow_denseGrowth p' hw'
  have hReal : Tendsto (fun g => (wpProbability G g (p' g)).real
      {X | (nativeSourceSpectrumPointAg W hG S R g (p' g) X).count ℝ≥0
        (nnrealPrefixWindow t) < r}) atTop (𝓝 0) := by
    by_cases hc₀ : c = 0
    · exact original_subcubic_wp_spectral_prefix_of_bmz_and_native_opening T W hG
        (nativeP2SpectrumReadout W hG S R) Slices MI C₀ p' β hDense hw' (hc₀ ▸ hr') hLabels F D hChoquet₀ hChoquet hMin hHess hBow hArea
        hHeat hBishop hCap hResistance hBC BMZ r t ht
    · exact original_cubic_wp_spectral_prefix_of_bmz_and_native_opening T W hG
        (nativeP2SpectrumReadout W hG S R) Slices MI C₀ p' β hDense c (lt_of_le_of_ne hcNonneg (fun h => hc₀ h.symm)) hr' hLabels F D hChoquet₀ hChoquet hMin
        hHess hBow hArea hHeat hBishop hCap hResistance hBC BMZ r t ht
  apply hReal.congr'
  filter_upwards [hAgree] with g hg
  rw [hg]

end WP.V5.DenseCapCount
