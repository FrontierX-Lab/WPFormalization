import Papers.WP.Proof.Local.DenseFiniteScreen
import Papers.WP.Proof.Local.SupercubicActual

/-! The subcubic branch in the original marked window. The local estimate is
applied directly to a measurable cover of the physical failure event. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators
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

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)
  (Col : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _ => 0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)

local notation "M" g:max => G.Moduli g (n g) (fun _ => 0)
local notation "μ" g:max => wpProbability G g (n g)
local notation "C" g:max X:max R:max => NativeScoreCapCandidates A hc T (β g) X R (Icc 1 2)

set_option maxHeartbeats 2600000 in
-- Combine uniform physical budgets with the marked count on the same cut.
include MI in
/-- On the subcubic band, only the resistance and quadratic defects
contribute to the rejected count. -/
theorem subcubic_screen_mean
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (R b Cₐ Cₑ Cₙ : ℝ) (hR : 0 < R) (hN : 0 ≤ Cₙ)
    {ε U : ℝ} (hε : 0 < ε) (hU : 0 < U)
    (hLocal : CanonicalOpeningEstimate Slices ε b Cₐ Cₑ Cₙ U) :
    ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let L₀ := 2 * R * (denseCollapseCutoffs P g (n g)).2.1
      let H₀ := (denseCollapseCutoffs P g (n g)).2.2
      let Y := H₀ + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ * (Real.sqrt K + L₀))
      let e := ENNReal.ofReal (Cₑ * ((Real.log K)⁻¹ + L₀ ^ 2 * Y))
      let I := ↥(capScoreMarkIndices g (n g) (Icc (1 : ℝ) 2))
      let L := fun j : I => capScoreRadius P g (n g) (j.val + 2) R
      let O := fun j : I => OriginalCapOrbit T (g := g) (n := n g) (k := j.val + 2)
      ∃ F : ∀ j : I, ∀ o : O j, OriginalCapChildFamily T (hc := hc) (L j) (β g) o,
      ∃ E : ∀ j : I, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
        (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j)
          W Slices (T.cut_stable o.val) (F j o)) ∧
        (∀ j o x, physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
          (originalCapOrbitChild T o) x a e ⊆ E j o x) ∧
        let B := fun X : M g =>
          ∑ j : I, ((nativeRejectedCapCandidates A hc T (β g) (L j) X (j.val + 2)
            (F j) (E j)).card : ℝ≥0∞)
        let bound := ENNReal.ofReal (4 * R ^ 2 * (Cₙ * (K ^ (-1 / 6 : ℝ) * Real.log K)) +
          (R ^ 4 / 4) *
          (denseQ g (n g) * areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g)) /
            denseS P g (n g) ^ 4))
        Measurable B ∧ (∫⁻ X, B X ∂(μ g)) ≤ bound ∧ (μ g) {X | 1 ≤ B X} ≤ bound := by
  classical
  obtain ⟨hKtop, _, _, hHtop, hLY⟩ := subcubic_collapse_cutoff_scales P n hn hCollapse hsub b
  have hWaist := hLY.const_mul (2*R)
  simp only [mul_zero] at hWaist
  filter_upwards [exists_original_marked_bad_window_mean_bound_ae Slices T MI n hn hsub
    R hR.le β hLabels, hKtop.eventually_ge_atTop (max 3 (U^2)),
    hHtop.eventually_ge_atTop 0, hWaist.eventually_lt_const hε, eventually_ge_atTop (1:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hBound hKscale hH hSmall hg hn₂
  dsimp only at hBound ⊢
  obtain ⟨F, hF, hMean⟩ := hBound
  let K := (denseCollapseCutoffs P g (n g)).1
  let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
  let H₀ := (denseCollapseCutoffs P g (n g)).2.2
  let Y := H₀+2+b⁻¹
  let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
  let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
  let I := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
  let L := fun j : I => capScoreRadius P g (n g) (j.val+2) R
  let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
  let p := Cₙ*(K^(-1/6:ℝ)*Real.log K)
  have hK : 3 ≤ K := (le_max_left _ _).trans hKscale
  have hp : 0 ≤ p := mul_nonneg hN (mul_nonneg (Real.rpow_nonneg (by linarith only [hK]) _)
    (Real.log_nonneg (by linarith only [hK])))
  have hu : U ≤ Real.sqrt K := by
    apply (sq_le_sq₀ hU.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith only [hK])]
    exact (le_max_right _ _).trans hKscale
  have hSmall' : L₀*Y ≤ ε := by
    change (2*R*(denseCollapseCutoffs P g (n g)).2.1)*Y ≤ ε
    rw [mul_assoc]
    exact hSmall.le
  choose E hMeas hInv hSub hAE using fun (j : I) (o : O j) =>
    finite_opening_screen Slices T hg o (L j) a e
  refine ⟨F, E, hF, hSub, ?_⟩
  have hCount := hMean E p hp hMeas hInv (fun j o => by
    filter_upwards [hAE j o, ae_restrict_mem (measurableSet_positiveWaistWindow (L j))]
      with x heq hx
    intro _
    rw [measure_congr heq]
    have hIndex : j.val ∈ capScoreMarkIndices g (n g) (Icc (1:ℝ) 2) := j.property
    unfold capScoreMarkIndices at hIndex
    simp only [Finset.mem_filter] at hIndex
    have hm : capMark g (n g) (j.val+2) ∈ Icc (1:ℝ) 2 := hIndex.2
    obtain ⟨hLeft, hRight⟩ := subcubic_cap_size_band P hg hn₂ hm
    change K ≤ ((j.val+2:ℕ):ℝ)-1 at hLeft
    change ((j.val+2:ℕ):ℝ)-1 ≤ 2*K at hRight
    have hN' : 2 ≤ j.val+1 := by
      by_contra! hs
      have hj : j.val = 0 := by omega
      rw [hj] at hLeft
      norm_num at hLeft
      linarith only [hK, hLeft]
    have hSize : ((j.val+1+2:ℕ):ℝ) = ((j.val+2:ℕ):ℝ)+1 := by push_cast; ring
    have hL : L j ≤ L₀ := by
      have hd := (dense_parameters_positive P g (n g) hg hn₂).2.2.2.2
      change R*(((j.val+2:ℕ):ℝ)-1)/denseS P g (n g) ≤ L₀
      calc
        _ ≤ R*(2*K)/denseS P g (n g) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRight hR.le) hd.le
        _ = _ := by
          change R*(2*K)/denseS P g (n g) = 2*R*(K/denseS P g (n g))
          ring
    have hResult := selected_opening_estimate Slices T hN hLocal hN' o x hK
      (by linarith only [hSize, hLeft]) (by linarith only [hSize, hRight]) hu hH
      ((hx 0).trans hL) hSmall'
    refine hResult.trans (ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      ((sq_le_sq₀ (x.property 0).le ((x.property 0).le.trans (hx 0))).mpr (hx 0)) (by norm_num)))
  simp_rw [original_marked_bad_count_eq_native_rejects A hc T (β g) _ _ Slices] at hCount
  refine ⟨hCount.1, hCount.2, ?_⟩
  have hMarkov := meas_ge_le_lintegral_div («μ» := wpProbability G g (n g))
    hCount.1.aemeasurable (by norm_num : (1:ℝ≥0∞) ≠ 0) (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
  rw [div_one] at hMarkov
  exact hMarkov.trans hCount.2

set_option maxHeartbeats 2600000 in
-- Compare the spectral window and score caps on the identical sample.
include Slices MI Col in
open scoped Classical in
/-- Every fixed score radius gives the original prefix comparison. -/
theorem subcubic_fixed_score
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0 < b) (hA : 0 ≤ Cₐ) (hE : 0 < Cₑ) (hN : 0 ≤ Cₙ)
    {ε U : ℝ} (hε : 0 < ε) (hU : 0 < U)
    (hLocal : CanonicalOpeningEstimate Slices ε b Cₐ Cₑ Cₙ U)
    (R : ℝ) (hR : 0 < R) (r : ℕ) (Q : ℝ≥0) (hQ : 0 < Q) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ g in atTop, (μ g) {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow Q) < r} ≤
      (μ g) {X | Fintype.card (NativeScoreCapCandidates A hc T (β g) X R (Ioc 1 2)) < r} +
        ENNReal.ofReal η := by
  have hTrials := native_subcubic_disjoint_accepted_trials_fixed A hc T n β hn hsub R hR.le r
  have hNest := native_subcubic_score_nesting_tendsto_zero A hc T W Slices MI Col
    n hn hsub β hLabels R hR.le
  have hNesting := hNest.eventually_lt_const
    (ENNReal.ofReal_pos.mpr (show 0 < η/2 by positivity))
  have hReady := subcubic_screen_mean W Slices T MI n β hn hCollapse hsub hLabels
    R b Cₐ Cₑ Cₙ hR hN hε hU hLocal
  have hMeanLimit := original_subcubic_screen_mean_majorant_tendsto_zero
    P n hn hCollapse hsub R Cₙ 0
  simp only [zero_div, add_zero] at hMeanLimit
  have hMajorant := hMeanLimit.eventually_lt_const
    (ENNReal.ofReal_pos.mpr (show 0 < η/2 by positivity))
  have hP₂ := original_subcubic_p2_prefix_of_marked_score_caps W hG readout Slices T
    n hn hCollapse hsub R b Cₐ Cₑ hR.le hb hA hE r Q hQ β
  filter_upwards [hTrials,hReady,hMajorant,hP₂,hNesting] with g hTrials hReady hMajorant hP₂ hNest
  dsimp only at hReady hMajorant
  obtain ⟨F,E',hFam,hSound,hEstimate⟩ := hReady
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

set_option maxHeartbeats 1800000 in
-- Take the zero-error limit after fixing the score radius.
include Slices MI Col in
/-- All finite positive thresholds in the original subcubic window. -/
theorem subcubic_prefix
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0 < b) (hA : 0 ≤ Cₐ) (hE : 0 < Cₑ) (hN : 0 ≤ Cₙ)
    {ε U : ℝ} (hε : 0 < ε) (hU : 0 < U)
    (hLocal : CanonicalOpeningEstimate Slices ε b Cₐ Cₑ Cₙ U) :
    ∀ (r : ℕ) (J : ℝ≥0), 0 < J →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow J) < r}) atTop (𝓝 0) := by
  intro r Q hQ
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨R,hR,hCount⟩ := native_subcubic_fixed_score_cap_shortfall A hc T W Slices MI Col
    n β hn hsub hLabels r (η/4) (by positivity)
  have hCompare := subcubic_fixed_score W hG readout
    Slices T MI Col n β hn hCollapse hsub hLabels b Cₐ Cₑ Cₙ hb hA hE hN hε hU hLocal
    R hR r Q hQ (η/4)
    (by positivity)
  filter_upwards [hCount,hCompare] with g hCount hCompare
  let A₀ := {X : M g | (readout.point g (n g) X).count
    ℝ≥0 (nnrealPrefixWindow Q) < r}
  have hRate : (μ g) A₀ ≤ ENNReal.ofReal (η/2) :=
    hCompare.trans ((add_le_add hCount le_rfl).trans_eq
      ((ENNReal.ofReal_add (show 0 ≤ η / 4 by positivity)
        (show 0 ≤ η / 4 by positivity)).symm.trans (congrArg ENNReal.ofReal (by ring))))
  have hsmall := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRate
  rw [ENNReal.toReal_ofReal (by positivity)] at hsmall
  have hnneg : 0 ≤ (μ g).real A₀ := measureReal_nonneg
  change dist ((μ g).real A₀) 0 < η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnneg]
  exact hsmall.trans_lt (show η/2 < η by linarith)


end WP.V5.DenseCapCount
end


/-! The finite positive cubic ratio. The actual physical rejection test is
Borel and invariant, and its conditional failure estimate controls the marked count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix
open WP.V5.DenseShifts WP.V5.DenseGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.CuspOpening WP.Geometry.HyperbolicThin WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead WP.V5.Spectral.PlanarCutoffs

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u, v, w, z} G H)
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _ => 0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
local notation "M" g:max => G.Moduli g (n g) (fun _ => 0)
local notation "μ" g:max => wpProbability G g (n g)
local notation "C" g:max X:max => NativeCrossoverCandidates A hc T (β g) X

set_option maxHeartbeats 3400000 in
-- The comparison uses the jointly marked cap, spectral readout and native count.
include Slices MI C₀ in
/-- Prefix collapse in the finite positive cubic band. -/
theorem crossover_prefix (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0 < c) (hcubic : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0 < b) (hA : 0 ≤ Cₐ) (hE : 0 < Cₑ) (hN : 0 ≤ Cₙ)
    {ε U : ℝ} (hε : 0 < ε) (hU : 0 < U)
    (hLocal : CanonicalOpeningEstimate Slices ε b Cₐ Cₑ Cₙ U) :
    ∀ (r : ℕ) (J : ℝ≥0), 0 < J →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow J) < r}) atTop (𝓝 0) := by
  classical
  let m g := ∫ X : M g, (originalCrossoverCapCount H X:ℝ) ∂μ g
  let p g := Cₙ*((crossoverCutoffSize g:ℝ)^(-1/6:ℝ)*Real.log (crossoverCutoffSize g:ℝ))
  let h g := crossoverTileThreshold g
  let ρ g := p g+(crossoverCapLength g)^2/16
  have hK : ∀ᶠ g in atTop, 3 ≤ (crossoverCutoffSize g:ℝ) :=
    crossover_cutoff_size_tendsto.eventually_ge_atTop 3
  have hp : ∀ᶠ g in atTop, 0≤p g := by
    filter_upwards [hK] with g hg
    exact mul_nonneg hN (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.log_nonneg (by linarith)))
  have hρ₀ : ∀ᶠ g in atTop, 0 ≤ ρ g := by
    filter_upwards [hp] with g hg
    dsimp only [ρ]
    positivity
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h' := (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp
      (original_cubic_screen_error_tendsto_zero P n hn c hcubic₀ hcubic Cₙ 0 b hb)
    simp only [ENNReal.toReal_zero, Function.comp_def, zero_div, add_zero] at h'
    apply h'.congr'
    filter_upwards [hρ₀] with g hg
    exact ENNReal.toReal_ofReal hg
  have hH : ∀ᶠ g in atTop, 2 ≤ h g := by
    have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    exact h.eventually_ge_atTop 2
  let ready (g : ℕ) (bad : ∀ X : M g, C g X → Prop) :=
    let B (X : M g) := ((nativeCrossoverFailures A hc T (β g) X (bad X)).card:ℝ≥0∞)
    let L := crossoverCapLength g
    let K : ℝ := crossoverCutoffSize g
    let Y := h g+2+b⁻¹
    Measurable B ∧ (∫⁻ X, B X ∂μ g) ≤ ENNReal.ofReal (ρ g*m g) ∧
      ∀ (X : M g) (s : C g X), ¬bad X s →
        nativeCrossoverCapHasCutoff T (β g) X s
          (ENNReal.ofReal (Cₐ*(Real.sqrt K+L))) (ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y)))
  have hδ₀ : (0:ℝ) < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  have hReady : ∀ᶠ g in atTop, ∃ bad, ready g bad := by
    have hWaist := (crossover_trial_scales_vanish P n hn c hcubic₀ hcubic b hb).2.2.1
    filter_upwards [hH, hρ₀, hK, eventually_ge_atTop (2:ℕ),
      crossover_cap_length_tendsto_zero.eventually_lt_const hδ₀,
      (dense_cusps_tendsto n hn).eventually_ge_atTop (2:ℕ),
      hWaist.eventually_lt_const hε, crossover_cutoff_size_tendsto.eventually_ge_atTop (U^2)]
      with g hgH hργ hKg hg hδ hn₂ hSmall hU₂
    obtain ⟨F, hFam, hMean⟩ := exists_original_crossover_marked_bad_mean_bound_ae Slices T MI
      hg hn₂ (β g) (hLabels g (by unfold WP.Stable; omega))
    let L := crossoverCapLength g
    let K : ℝ := crossoverCutoffSize g
    let Y := h g+2+b⁻¹
    let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
    let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y))
    let I := ↥(crossoverCapBand g)
    let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
    have hu : U ≤ Real.sqrt K := by
      apply (sq_le_sq₀ hU.le (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      exact hU₂
    choose E' hMeas hInv hSound hAE using fun (j : I) (o : O j) =>
      finite_opening_screen Slices T (by omega : 1 ≤ g) o L a e
    obtain ⟨hMeasCount, hMeanCount⟩ := hMean E' (ENNReal.ofReal (ρ g)) ENNReal.ofReal_ne_top
      hMeas hInv (fun j o => by
        filter_upwards [hAE j o, ae_restrict_mem (measurableSet_positiveWaistWindow L)]
          with x heq hx
        intro _
        dsimp only
        rw [measure_congr heq]
        have hBand := crossover_cap_band_size j.property
        have hKN : 3 ≤ crossoverCutoffSize g := by exact_mod_cast hKg
        have hLo : crossoverCutoffSize g ≤ j.val + 1 + 2 := by omega
        have hHi : j.val + 1 + 2 ≤ 2*crossoverCutoffSize g+2 := by omega
        have hN' : 2 ≤ j.val + 1 := by omega
        have hResult := selected_opening_estimate Slices T hN hLocal hN' o x hKg
          (by exact_mod_cast hLo) (by exact_mod_cast hHi) hu
          (show 0 ≤ h g by linarith only [hgH]) (hx 0) hSmall.le
        refine hResult.trans (ENNReal.ofReal_le_ofReal ?_)
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          ((sq_le_sq₀ (x.property 0).le ((x.property 0).le.trans (hx 0))).mpr (hx 0))
          (by norm_num)))
    refine ⟨nativeCrossoverMarkedBad T (β g) F E',?_⟩
    dsimp only [ready]
    simp_rw [native_crossover_marked_reject_count_eq Slices T]
    refine ⟨hMeasCount,?_,?_⟩
    · let : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
      have hI := (original_crossover_cap_count_memLp T C₀ hδ (n:=n g) 1).integrable le_rfl
      have hμ : (∫⁻ X : M g, (originalCrossoverCapCount H X:ℝ≥0∞) ∂μ g) = ENNReal.ofReal (m g) := by
        simpa only [ENNReal.ofReal_natCast,m] using
          (ofReal_integral_eq_lintegral_ofReal hI
            (ae_of_all _ (fun X => Nat.cast_nonneg (originalCrossoverCapCount H X)))).symm
      change _ ≤ ENNReal.ofReal (ρ g) *
        (∫⁻ X : M g, (originalCrossoverCapCount H X:ℝ≥0∞) ∂μ g) at hMeanCount
      rw [hμ,← ENNReal.ofReal_mul hργ] at hMeanCount
      exact hMeanCount
    · intro X s hs
      exact native_crossover_cutoff_of_marked_good Slices T (β g) F E' (by omega)
        hFam _ _ hSound X s hs
  let reject (g : ℕ) : ∀ X : M g, C g X → Prop :=
    if hg : ∃ bad, ready g bad then hg.choose else fun _ _ => True
  have hReject : ∀ᶠ g in atTop, ready g (reject g) := by
    filter_upwards [hReady] with g hg
    dsimp only [reject]
    rw [dite_eq_left hg]
    exact hg.choose_spec
  intro r J hJ
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  exact original_cubic_wp_spectral_prefix_of_native_screen T W hG readout Slices MI C₀ n β
    hn c hcubic₀ hcubic hLabels b Cₐ Cₑ hb hA hE reject ρ hρ hρ₀
    (hReject.mono (fun _ hg => ⟨hg.1, hg.2.1⟩)) (hReject.mono (fun _ hg => hg.2.2))
    r (fun _ => J) ((crossover_centered_trial_budgets P n hn c hcubic₀ hcubic
      b 0 Cₑ hb le_rfl hE r J hJ').mono (fun _ h => h.2.2.2.2.1))

end WP.V5.DenseCapCount
end

/-! Complete the three subsequence cases with the genuine genus bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix WP.V5.DenseShifts
open WP.V5.DenseGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.CuspOpening WP.Geometry.HyperbolicThin WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead WP.V5.Spectral.PlanarCutoffs
open WP.V5.DenseScales WP.V5.EndpointWaists WP.V5.RawFibre

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u, v, w, z} G H)
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (Reg : SpectralClassicalRegularity W hG) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T)

set_option maxHeartbeats 2300000 in
-- Keep the same sampled surface when extending the cusp sequence.
include Slices MI C₀ in
/-- The dense-window conclusion from the one-boundary estimate. -/
theorem dense_collapse_from_opening
    (b Cₐ Cₑ Cₙ : ℝ) (hb : 0 < b) (hA : 0 ≤ Cₐ) (hE : 0 < Cₑ) (hN : 0 ≤ Cₙ)
    {ε U : ℝ} (hε : 0 < ε) (hU : 0 < U)
    (hLocal : CanonicalOpeningEstimate Slices ε b Cₐ Cₑ Cₙ U)
    (n : ℕ → ℕ) (hw : CollapseWindow n) :
    (∀ (k : ℕ) (e : ℝ), 0 < e → Tendsto (fun g => wpProbability G g (n g)
      {X | e < |supercriticalScale P g (n g) *
        sourceDensePositiveQuarterRank W hG Reg g (n g) k X|}) atTop (𝓝 0)) ∧
    (∀ K : Set (PointMeasure ℝ≥0), IsCompact K →
      Tendsto (fun g => wpProbability G g (n g)
        {X | sourceDenseSpectrumPointAg W hG Reg g (n g) X ∈ K}) atTop (𝓝 0)) := by
  classical
  apply original_dense_rank_and_nontight_of_full_branch_laws W hG Reg
    (finite_puncture_negative_form W hG) n hw
  intro p c hcNonneg hp hcRatio k t ht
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
      {X | (sourceDenseSpectrumPointAg W hG Reg g (p' g) X).count ℝ≥0
        (nnrealPrefixWindow t) < k+1}) atTop (𝓝 0) := by
    by_cases hc₀ : c = 0
    · exact subcubic_prefix W hG (classicalP2SpectrumReadout W hG Reg) Slices T MI C₀
        p' β hDense hw' (hc₀ ▸ hr') hLabels b Cₐ Cₑ Cₙ hb hA hE hN hε hU hLocal (k+1) t ht
    · exact crossover_prefix T W hG (classicalP2SpectrumReadout W hG Reg) Slices MI C₀
        p' β hDense c (lt_of_le_of_ne hcNonneg (fun h => hc₀ h.symm)) hr' hLabels
        b Cₐ Cₑ Cₙ hb hA hE hN hε hU hLocal (k+1) t ht
  have h := (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp hReal
  rw [ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards [hAgree] with g hg
  let := wpProbability_isFinite G g (p' g)
  rw [Function.comp_apply,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (wpProbability G g (p' g)) _)]
  simp only [sourceCollapsePrefixShortfall]
  rw [←hg]

end WP.V5.DenseCapCount
end
