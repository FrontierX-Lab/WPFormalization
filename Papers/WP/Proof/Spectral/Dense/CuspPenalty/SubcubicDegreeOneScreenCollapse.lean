import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicMarkedNativeScreen
import Papers.WP.Proof.RandomGeometry.V5Dense.SubcubicDegreeOneOpeningMean
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapSelection
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapLengthExceptions

/-! P.2 and P.3 on the same original subcubic WP spectrum. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators Classical
universe u v w z
namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.Probability
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording WP.V5.EndpointWaists
open WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales
open WP.V5.CuspOpening WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Spectral.PlanarCutoffs

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (Col : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)

local notation "M" g:max => G.Moduli g (n g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (n g)
local notation "C" g:max X:max R:max => NativeScoreCapCandidates A hc T (β g) X R (Icc 1 2)

/-- The joint Borel rejection screen and its domination on the actual degree-one caps in the marked window. -/
def OriginalSubcubicJointOpeningChart (b Cₐ Cₑ Cₙ : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
      let H₀ := (denseCollapseCutoffs P g (n g)).2.2
      let Y := H₀ + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
      let J := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) R
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) ∧
      (∀ j o, InvariantObservable W Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) ∧
      ∀ j o, ∀ᵐ x ∂positiveWaistWindowMeasure (L j),
        (physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) x a e ⊆ E j o x) ∧
        let N := j.val+1
        ∃ (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
          (V : ClassicalWPTypeSource B 0 (N+2) hs) (R : ClassicalFiniteGeometrySource)
          (D : ClassicalFiniteWPDictionary B N hs V R)
          (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x)
          (oldBad : Set (G.Moduli 0 (N+2) (fun _=>0))),
          Measurable realize ∧
          labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          wpProbability G 0 (N+2) oldBad ≤
            ENNReal.ofReal (Cₙ*resistanceFailureRate (Real.sqrt (((j.val+2:ℕ):ℝ)+1))) ∧
          ∀ᵐ X ∂wpProbability G 0 (N+2), (realize ∘ D.encode) X ∈ E j o x →
            X ∈ oldBad ∪ {X | H₀ < originalWPNormalizedTileHeight D X}

include MI in
/-- The joint marked bad-cap bound on the original finite native catalogue.
The Borel screen contains every physical failure, including those at exceptional waists. -/
theorem original_subcubic_bad_cap_mean_of_joint_opening_chart
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (R b Cₐ Cₑ Cₙ : ℝ) (hR : 0<R) (hN : 0≤Cₙ)
    (hChart : OriginalSubcubicJointOpeningChart W Slices T n b Cₐ Cₑ Cₙ) :
    ∃ Cₒ : ℝ, 0 < Cₒ ∧ ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
      let H₀ := (denseCollapseCutoffs P g (n g)).2.2
      let Y := H₀ + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
      let I := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : I => capScoreRadius P g (n g) (j.val+2) R
      let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : I, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) (L j) (β g) o,
      ∃ E : ∀ j : I, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
        (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j)
          W Slices (T.cut_stable o.val) (F j o)) ∧
        (∀ j o x, physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) x a e ⊆ E j o x) ∧
        let B := fun X : M g =>
          ∑ j : I, ((nativeRejectedCapCandidates A hc T (β g) (L j) X (j.val+2)
            (F j) (E j)).card : ℝ≥0∞)
        let bound := ENNReal.ofReal (4*R^2*(Cₙ*(K^(-1/6:ℝ)*Real.log K)+Cₒ/H₀^2)+(R^4/4)*
          (denseQ g (n g)*areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g))/denseS P g (n g)^4))
        Measurable B ∧ (∫⁻ X, B X ∂(μ g)) ≤ bound ∧ (μ g) {X | 1 ≤ B X} ≤ bound := by
  obtain ⟨Cₒ,hCₒ,hFibre⟩ := exists_original_subcubic_marked_bad_mean_from_degree_one_opening_ae
    Slices T MI n hn hCollapse hsub R Cₙ hR.le hN β hLabels
  refine ⟨Cₒ,hCₒ,?_⟩
  filter_upwards [hFibre,hChart R hR] with g hFibre hChart
  dsimp only at hFibre hChart ⊢
  obtain ⟨F,hFam,hMean⟩ := hFibre
  obtain ⟨E,hMeas,hInv,hDom⟩ := hChart
  let K := (denseCollapseCutoffs P g (n g)).1
  let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
  let H₀ := (denseCollapseCutoffs P g (n g)).2.2
  let Y := H₀+2+b⁻¹
  let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
  let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
  let I := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
  let L := fun j : I => capScoreRadius P g (n g) (j.val+2) R
  let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
  let Good (j : I) (o : O j) (x : PositiveLengths 1) :=
    physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
      (originalCapOrbitChild T o) x a e ⊆ E j o x
  have hGood (j : I) (o : O j) : ∀ᵐ x ∂positiveWaistWindowMeasure (L j), Good j o x :=
    (hDom j o).mono (fun _ hx => hx.1)
  choose E' hMeas' hInv' hInclusion hRejectAll hEqual using fun (j : I) (o : O j) =>
    exists_borel_screen_rejecting_null_waists Slices (T.cut o.val) (T.cut_stable o.val)
      (L j) (Good j o) (hGood j o) (originalCapOrbitChild T o) (E j o) (hMeas j o) (hInv j o)
  have hSound (j : I) (o : O j) (x : PositiveLengths 1) :
      physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) x a e ⊆ E' j o x := by
    by_cases hx : Good j o x
    · exact hx.trans (hInclusion j o x)
    · rw [hRejectAll j o x hx]
      exact subset_univ _
  refine ⟨F,E',hFam,hSound,hMean E' hMeas' hInv' ?_⟩
  intro j o
  filter_upwards [hDom j o,hEqual j o] with x hChart hEq
  rw [hEq]
  exact hChart.2

/-- The marked physical screen, its BMZ domination, and its invariant measurable null error. -/
def OriginalSubcubicExactJointOpeningChart (b Cₐ Cₑ Cₙ : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
      let H₀ := (denseCollapseCutoffs P g (n g)).2.2
      let Y := H₀ + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
      let J := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) R
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ E N₀ : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) ∧
      (∀ j o, InvariantObservable W Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) ∧
      (∀ j o x, physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) x a e ⊆ E j o x) ∧
      (∀ j o x, E j o x \ physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) x a e ⊆ N₀ j o x) ∧
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (N₀ j o))) ∧
      (∀ j o, InvariantObservable W Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (N₀ j o))) ∧
      (∀ j o, ∀ᵐ x ∂positiveWaistWindowMeasure (L j),
        let D := T.cut o.val
        let c := originalCapOrbitChild T o
        G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) (N₀ j o x) = 0) ∧
      ∀ j o, ∀ᵐ x ∂positiveWaistWindowMeasure (L j),
        let N := j.val+1
        ∃ (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
          (V : ClassicalWPTypeSource B 0 (N+2) hs) (R : ClassicalFiniteGeometrySource)
          (D : ClassicalFiniteWPDictionary B N hs V R)
          (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x)
          (oldBad : Set (G.Moduli 0 (N+2) (fun _=>0))),
          Measurable realize ∧
          labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          wpProbability G 0 (N+2) oldBad ≤
            ENNReal.ofReal (Cₙ*resistanceFailureRate (Real.sqrt (((j.val+2:ℕ):ℝ)+1))) ∧
          ∀ᵐ X ∂wpProbability G 0 (N+2), (realize ∘ D.encode) X ∈ E j o x →
            X ∈ oldBad ∪ {X | H₀ < originalWPNormalizedTileHeight D X}

include MI in
/-- The joint marked bad-cap bound on the original finite native catalogue.
The Borel screen contains every physical failure and counts precisely these failures almost surely. -/
theorem original_subcubic_bad_cap_mean_of_exact_joint_opening_chart
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (R b Cₐ Cₑ Cₙ : ℝ) (hR : 0<R) (hN : 0≤Cₙ)
    (hChart : OriginalSubcubicExactJointOpeningChart W Slices T n b Cₐ Cₑ Cₙ) :
    ∃ Cₒ : ℝ, 0 < Cₒ ∧ ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
      let H₀ := (denseCollapseCutoffs P g (n g)).2.2
      let Y := H₀ + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
      let I := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : I => capScoreRadius P g (n g) (j.val+2) R
      let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ F : ∀ j : I, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) (L j) (β g) o,
      ∃ E : ∀ j : I, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
        (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j)
          W Slices (T.cut_stable o.val) (F j o)) ∧
        (∀ j o x, physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) x a e ⊆ E j o x) ∧
        let B := fun X : M g =>
          ∑ j : I, ((nativeRejectedCapCandidates A hc T (β g) (L j) X (j.val+2)
            (F j) (E j)).card : ℝ≥0∞)
        let bound := ENNReal.ofReal (4*R^2*(Cₙ*(K^(-1/6:ℝ)*Real.log K)+Cₒ/H₀^2)+(R^4/4)*
          (denseQ g (n g)*areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g))/denseS P g (n g)^4))
        Measurable B ∧ (∫⁻ X, B X ∂(μ g)) ≤ bound ∧ (μ g) {X | 1 ≤ B X} ≤ bound ∧
        (fun X : M g => ∑ j : I, ((nativeRejectedCapCandidates A hc T (β g) (L j) X (j.val+2)
          (F j) (fun o x => physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
            (originalCapOrbitChild T o) x a e)).card : ℝ≥0∞)) =ᵐ[μ g] B := by
  obtain ⟨Cₒ,hCₒ,hFibre⟩ := exists_original_subcubic_marked_bad_mean_from_degree_one_opening_ae
    Slices T MI n hn hCollapse hsub R Cₙ hR.le hN β hLabels
  refine ⟨Cₒ,hCₒ,?_⟩
  filter_upwards [hFibre,hChart R hR,eventually_ge_atTop (2:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hFibre hChart hg hn₂
  dsimp only at hFibre hChart ⊢
  obtain ⟨F,hFam,hMean⟩ := hFibre
  obtain ⟨E,N,hMeas,hInv,hSub,hGap,hMeasN,hInvN,hNull,hDom⟩ := hChart
  let K := (denseCollapseCutoffs P g (n g)).1
  let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
  let H₀ := (denseCollapseCutoffs P g (n g)).2.2
  let Y := H₀+2+b⁻¹
  let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
  let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
  let I := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
  let L := fun j : I => capScoreRadius P g (n g) (j.val+2) R
  let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
  obtain ⟨hMeasCount,hMean,hMarkov⟩ := hMean E hMeas hInv hDom
  refine ⟨F,E,hFam,hSub,hMeasCount,hMean,hMarkov,?_⟩
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  exact original_native_marked_bad_count_ae_eq A hc T (β g) Slices
    (fun j : I => j.val+2) L hg hn₂ hs (hLabels g hs) F _ E N hFam
      hSub hGap hMeasN hInvN hNull


include Slices MI Col in
/-- At every fixed physical score radius, the actual WP spectral shortfall
is bounded by the same native marked-cap count shortfall up to a vanishing
error. Both the rejected caps and nesting are on that exact sample. -/
theorem original_subcubic_wp_fixed_score_prefix_of_degree_one_chart_ae
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0<b) (hA : 0≤Cₐ) (hE : 0<Cₑ) (hN : 0≤Cₙ)
    (hChart : OriginalSubcubicJointOpeningChart W Slices T n b Cₐ Cₑ Cₙ)
    (R : ℝ) (hR : 0 < R) (r : ℕ) (Q : ℝ≥0) (hQ : 0 < Q) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ g in atTop, (μ g) {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow Q) < r} ≤
      (μ g) {X | Fintype.card (NativeScoreCapCandidates A hc T (β g) X R (Ioc 1 2)) < r} +
        ENNReal.ofReal η := by
  have hTrials := native_subcubic_disjoint_accepted_trials_fixed A hc T n β hn hsub R hR.le r
  have hNest := native_subcubic_score_nesting_tendsto_zero A hc T W Slices MI Col n hn hsub β hLabels R hR.le
  have hNesting := hNest.eventually_lt_const
    (ENNReal.ofReal_pos.mpr (show 0 < η/2 by positivity))
  obtain ⟨Cₒ,_,hReady⟩ := original_subcubic_bad_cap_mean_of_joint_opening_chart
    W Slices T MI n β hn hCollapse hsub hLabels R b Cₐ Cₑ Cₙ hR hN hChart
  have hMeanLimit := original_subcubic_screen_mean_majorant_tendsto_zero P n hn hCollapse hsub R Cₙ Cₒ
  have hMajorant := hMeanLimit.eventually_lt_const (ENNReal.ofReal_pos.mpr (show 0 < η/2 by positivity))
  have hP₂ := original_subcubic_p2_prefix_of_marked_score_caps W hG readout Slices T
    n hn hCollapse hsub R b Cₐ Cₑ hR.le hb hA hE r Q hQ β
  filter_upwards [hTrials,hReady,hMajorant,hP₂,hNesting] with g hTrials hReady hMajorant hP₂ hNest
  dsimp only at hReady hMajorant
  obtain ⟨F,E',hFam,hSound,hEstimate⟩ := hReady
  let K := (denseCollapseCutoffs P g (n g)).1
  let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
  let H₀ := (denseCollapseCutoffs P g (n g)).2.2
  let Y := H₀+2+b⁻¹
  let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
  let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
  let I := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
  let L := fun j : I => capScoreRadius P g (n g) (j.val+2) R
  let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
  have hError := hEstimate.2.2
  let bad (X : M g) (s : C g X R) : Prop :=
    let j := s.1
    let o := s.2.1
    let p := ⟨X,s.2.2⟩
    F j o p (originalCapOrbitChild T o) ∈
      E' j o (actualLengths A hc (β g) (T.cut o.val)
        (capScoreRadius P g (n g) (j.val+2) R) p)
  have hBad : (μ g) {X | ∃ s : C g X R, bad X s} ≤ ENNReal.ofReal (η/2) := by
    refine (measure_mono ?_).trans (hError.trans hMajorant.le)
    intro X hX
    obtain ⟨s,hs⟩ := hX
    let k := s.1.val + 2
    let L := capScoreRadius P g (n g) k R
    let B := nativeRejectedCapCandidates A hc T (β g) L X k (F s.1) (E' s.1)
    have hMem : s.2 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
    have hone : (1:ℝ≥0∞) ≤ (B.card : ℝ≥0∞) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨s.2,hMem⟩)
    let z (j : ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))) : ℝ≥0∞ :=
      ((nativeRejectedCapCandidates A hc T (β g) (capScoreRadius P g (n g) (j.val+2) R)
        X (j.val+2) (F j) (E' j)).card : ℝ≥0∞)
    change 1 ≤ ∑ j, z j
    exact hone.trans (Finset.single_le_sum (f := z) (fun _ _ => zero_le) (Finset.mem_univ s.1))
  let A₀ := {X : M g | (readout.point g (n g) X).count
    ℝ≥0 (nnrealPrefixWindow Q) < r}
  refine (measure_mono (s := A₀) ?_).trans ((hTrials bad).trans ?_)
  · intro X hX
    rintro ⟨s,_,hAccept,hDisjoint⟩
    exact (not_lt_of_ge (hP₂ X F E' hFam hSound s hAccept hDisjoint)) hX
  · refine (add_le_add (add_le_add le_rfl hNest.le) hBad).trans_eq ?_
    rw [add_assoc, ←ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

include Slices MI Col in
/-- The subcubic branch of the original collapse follows on the native
WP spectrum from the one common degree-one chart. The count, rejection
estimate, disjointness and centered spectral trial are derived.
The certificate and the positive chart are needed only for almost
every physical waist length. -/
theorem original_subcubic_wp_spectral_prefix_of_degree_one_chart_ae
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0<b) (hA : 0≤Cₐ) (hE : 0<Cₑ) (hN : 0≤Cₙ)
    (hChart : OriginalSubcubicJointOpeningChart W Slices T n b Cₐ Cₑ Cₙ) :
    ∀ (r : ℕ) (J : ℝ≥0), 0<J →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow J) < r}) atTop (𝓝 0) := by
  intro r Q hQ
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨R,hR,hCount⟩ := native_subcubic_fixed_score_cap_shortfall A hc T W Slices MI Col
    n β hn hsub hLabels r (η/4) (by positivity)
  have hCompare := original_subcubic_wp_fixed_score_prefix_of_degree_one_chart_ae W hG readout
    Slices T MI Col n β hn hCollapse hsub hLabels b Cₐ Cₑ Cₙ hb hA hE hN hChart R hR r Q hQ (η/4)
    (by positivity)
  filter_upwards [hCount,hCompare] with g hCount hCompare
  let A₀ := {X : M g | (readout.point g (n g) X).count
    ℝ≥0 (nnrealPrefixWindow Q) < r}
  have hRate : (μ g) A₀ ≤ ENNReal.ofReal (η/2) :=
    hCompare.trans ((add_le_add hCount le_rfl).trans_eq (by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring))
  have hsmall := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRate
  rw [ENNReal.toReal_ofReal (by positivity)] at hsmall
  have hnneg : 0 ≤ (μ g).real A₀ := measureReal_nonneg
  change dist ((μ g).real A₀) 0 < η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnneg]
  exact hsmall.trans_lt (show η/2 < η by linarith)

include Slices MI Col in
/-- Pointwise-length version of the original subcubic branch. -/
theorem original_subcubic_wp_spectral_prefix_of_degree_one_chart
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0<b) (hA : 0≤Cₐ) (hE : 0<Cₑ) (hN : 0≤Cₙ)
    (hChart : ∀ R : ℝ, 0 < R → ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
      let H₀ := (denseCollapseCutoffs P g (n g)).2.2
      let Y := H₀ + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
      let J := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) R
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∃ E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
      (∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E j o))) ∧
      (∀ j o, InvariantObservable W Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) (E j o))) ∧
      (∀ j o x, MeasurableSet (E j o x)) ∧
      (∀ j o x, physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) x a e ⊆ E j o x) ∧
      ∀ j o, ∀ x : PositiveLengths 1, (∀ e, x.val e ≤ L j) →
        let N := j.val+1
        ∃ (B : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
          (V : ClassicalWPTypeSource B 0 (N+2) hs) (R : ClassicalFiniteGeometrySource)
          (D : ClassicalFiniteWPDictionary B N hs V R)
          (realize : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x)
          (oldBad : Set (G.Moduli 0 (N+2) (fun _=>0))),
          Measurable realize ∧
          labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
            G.wpMeasure ((T.cut o.val).genus (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
              ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o)) ∧
          wpProbability G 0 (N+2) oldBad ≤
            ENNReal.ofReal (Cₙ*resistanceFailureRate (Real.sqrt (((j.val+2:ℕ):ℝ)+1))) ∧
          ∀ᵐ X ∂wpProbability G 0 (N+2), (realize ∘ D.encode) X ∈ E j o x →
            X ∈ oldBad ∪ {X | H₀ < originalWPNormalizedTileHeight D X}) :
    ∀ (r : ℕ) (J : ℝ≥0), 0<J →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow J) < r}) atTop (𝓝 0) := by
  apply original_subcubic_wp_spectral_prefix_of_degree_one_chart_ae W hG readout Slices T MI Col n β
    hn hCollapse hsub hLabels b Cₐ Cₑ Cₙ hb hA hE hN
  intro R hR
  filter_upwards [hChart R hR] with g h
  dsimp only at h ⊢
  obtain ⟨E,hMeas,hInv,_hFib,hSound,hDom⟩ := h
  refine ⟨E,hMeas,hInv,?_⟩
  intro j o
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow
    (capScoreRadius P g (n g) (j.val+2) R))] with x hx
  exact ⟨hSound j o x,hDom j o x hx⟩

end WP.V5.DenseCapCount
