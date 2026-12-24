import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverBMZNativeOpening
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverGoodProbability

/-! The actual good and physically disjoint caps left after (P.4). -/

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
  (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenAmbientWPLift W g (n g) X).group)
local notation "OldWP" g:max => G.Moduli g (n g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (n g)

local notation "C" g:max X:max =>
  NativeCrossoverCandidatesAtLift A hc T X (chosenAmbientWPLift W g (n g) X) (β g X)

include MI C₀ in
/-- On a measurable event of actual WP probability tending to one, the
retained original cubic caps are pairwise disjoint and each carries its
own physical cutoff. For every positive relative tolerance their number
is at least the corresponding fraction of the diverging original first moment. -/
theorem original_cubic_good_disjoint_physical_caps (hn : DenseGrowth n)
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
    ∃ Cₐ Cₑ : ℝ, 0 ≤ Cₐ ∧ 0 < Cₑ ∧
      let m g := ∫ X : OldWP g, (originalCrossoverCapCount H X : ℝ) ∂μ g
      Tendsto m atTop atTop ∧
      ∃ U : ∀ g (X : OldWP g), Finset (C g X),
        (∀ᶠ g in atTop, ∀ X : OldWP g,
          let L := crossoverCapLength g
          let K : ℝ := crossoverCutoffSize g
          let Y := crossoverTileThreshold g + 2 + capCircumference⁻¹
          let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
          let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y))
          let lift := chosenAmbientWPLift W g (n g) X
          (↑(U g X) : Set (C g X)).Pairwise (fun s t =>
            Disjoint (nativeCrossoverCapChamberAtLift A hc T X lift (β g X) s)
              (nativeCrossoverCapChamberAtLift A hc T X lift (β g X) t)) ∧
          ∀ s ∈ U g X, nativeCrossoverCapHasCutoffAtLift T X lift (β g X) s a e) ∧
        ∀ δ : ℝ, 0 < δ → ∃ E : ∀ g, Set (OldWP g), (∀ g, MeasurableSet (E g)) ∧
          Tendsto (fun g => (μ g).real (E g)) atTop (𝓝 1) ∧
          ∀ᶠ g in atTop, ∀ X ∈ E g, (1-δ)*m g ≤ ((U g X).card:ℝ) := by
  obtain ⟨Cₐ,Cₑ,Cₙ,Cₒ,hA,hE,hN,hO,hRate,hCutoff⟩ :=
    original_cubic_p4_physical_bad_cap_window T W Slices MI n β
      hn c hcubic₀ hcubic hLabels F D hChoquet₀ hChoquet
      hMin hHess hBow hArea hHeat hBishop hCap hResistance hBC BMZ
  let m g := ∫ X : OldWP g, (originalCrossoverCapCount H X : ℝ) ∂μ g
  let rate g := ENNReal.ofReal
    (Cₙ*((crossoverCutoffSize g:ℝ)^(-1/6:ℝ)*Real.log (crossoverCutoffSize g:ℝ)) +
      Cₒ/(crossoverTileThreshold g)^2 + (crossoverCapLength g)^2/16)
  let ρ g := (rate g).toReal
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by norm_num : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hRate
  let height g := crossoverTileThreshold g + 2 + capCircumference⁻¹
  let a g := ENNReal.ofReal (Cₐ*(Real.sqrt (crossoverCutoffSize g)+crossoverCapLength g))
  let e g := ENNReal.ofReal (Cₑ*((Real.log (crossoverCutoffSize g))⁻¹+(crossoverCapLength g)^2*height g))
  let B (g : ℕ) (bad : ∀ X : OldWP g, C g X → Prop) (X : OldWP g) :=
    ((nativeCrossoverFailures A hc T (β g) X (bad X)).card:ℝ≥0∞)
  let ready g bad :=
    AEMeasurable (B g bad) (μ g) ∧ (∫⁻ X, B g bad X ∂μ g) ≤ ENNReal.ofReal (ρ g*m g) ∧
      ∀ (X : OldWP g) (s : C g X), ¬bad X s → nativeCrossoverCapHasCutoff T (β g) X s (a g) (e g)
  have hδ₀ : (0:ℝ) < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  have hReady : ∀ᶠ g in atTop, ∃ bad, ready g bad := by
    filter_upwards [hCutoff,crossover_cap_length_tendsto_zero.eventually_lt_const hδ₀,
      eventually_ge_atTop (1:ℕ)] with g hgBad hShort hg
    let L := crossoverCapLength g
    let J := ↥(crossoverCapBand g)
    let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
    let badF (j : J) (o : O j) (x : PositiveLengths 1) :=
      physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) x (a g) (e g)
    obtain ⟨F,hFam,hMeas,hMean⟩ := hgBad
    let bad := nativeCrossoverMarkedBad T (β g) F badF
    have hCount (X : OldWP g) : B g bad X =
        ∑ j : J, ((nativeRejectedCapCandidates A hc T (β g) L X (j.val+2) (F j) (badF j)).card:ℝ≥0∞) := by
      change ((nativeCrossoverFailures A hc T (β g) X (bad X)).card:ℝ≥0∞) = _
      rw [native_crossover_marked_reject_count_eq Slices T (β g) F badF]
      exact Finset.sum_congr rfl (fun j _ => original_marked_bad_count_eq_native_rejects A hc T (β g)
        L X Slices (j.val+2) (F j) (badF j))
    refine ⟨bad, hMeas.congr (Eventually.of_forall fun X => (hCount X).symm),?_,?_⟩
    · let : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
      have hI := (original_crossover_cap_count_memLp T C₀ hShort (n:=n g) 1).integrable le_rfl
      have hM : (∫⁻ X : OldWP g, (originalCrossoverCapCount H X:ℝ≥0∞) ∂μ g) = ENNReal.ofReal (m g) := by
        simpa only [ENNReal.ofReal_natCast,m] using
          (ofReal_integral_eq_lintegral_ofReal hI
            (ae_of_all _ (fun X => Nat.cast_nonneg (originalCrossoverCapCount H X)))).symm
      simp_rw [hCount]
      change _ ≤ rate g * (∫⁻ X : OldWP g, (originalCrossoverCapCount H X:ℝ≥0∞) ∂μ g) at hMean
      rw [hM, ← ENNReal.ofReal_toReal (show rate g ≠ ⊤ from ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul (ENNReal.toReal_nonneg : 0 ≤ ρ g)] at hMean
      exact hMean
    · intro X s hGood
      exact native_crossover_cutoff_of_marked_good Slices T (β g) F badF (by omega)
        hFam (a g) (e g) (fun _ _ _ => subset_rfl) X s hGood
  let reject (g : ℕ) : ∀ X : OldWP g, C g X → Prop :=
    if hg : ∃ bad, ready g bad then hg.choose else fun _ _ => True
  have hReject : ∀ᶠ g in atTop, ready g (reject g) := by
    filter_upwards [hReady] with g hg
    dsimp only [reject]
    rw [dite_eq_left hg]
    exact hg.choose_spec
  have hm : Tendsto m atTop atTop :=
    original_crossover_cap_count_mean_tendsto_atTop H T MI n hn c hcubic₀ hcubic
  let U (g : ℕ) (X : OldWP g) := nativeCrossoverGood A hc T (β g) X (reject g X)
  refine ⟨Cₐ,Cₑ,hA,hE,hm,U,?_,?_⟩
  · have hWaist : (0:ℝ) < 2*epsilon := by norm_num [epsilon]
    filter_upwards [hReject,eventually_ge_atTop (1:ℕ),
      crossover_cap_length_tendsto_zero.eventually_lt_const hWaist] with g hReject hg hShort
    intro X
    constructor
    · intro s hs t ht hne
      exact native_crossover_cap_chambers_disjoint A hc T (β g) X hg hShort s t hne
        (native_crossover_good_incomparable A hc T (β g) X (reject g X) hs ht)
    · intro s hs
      exact hReject.2.2 X s (native_crossover_good_accepts A hc T (β g) X (reject g X) hs)
  · intro δ hδ
    exact native_crossover_good_caps_fraction_ae A hc T W Slices MI C₀ n β
      hn c hcubic₀ hcubic hLabels reject δ hδ ρ hρ (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (hReject.mono fun _ h => ⟨h.1,h.2.1⟩)

end WP.V5.DenseCapCount
