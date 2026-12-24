import Papers.WP.Proof.Local.DenseFibreCounts
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.DenseResidualInitial
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverSecondMoment

/-! Tightness on the S scale and the physical counts in the two finite bands. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.SupercriticalActualRates WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Task2.CriticalMoving.Joint
open scoped ENNReal NNReal _root_.Topology

namespace WP.V5.GenuineChildCut

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "S₀" => actualJointSpectralGeometry
local notation "R₀" => actualJointSpectralRealization
local notation "ξ₀" => nativeSourceSpectrumPointAg W₀ γ₀ S₀ R₀

open WP.V5.Stage1.PruningCapScoreComparison WP.V5.DenseScales WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.CuspOpening WP.V5.Local.ParabolicMean

local notation "P₀" => actualPsiTheory
  (Cutting.actual_boundary_from_three.mpr Sparse.Cubic.geometric_higher)
local notation "Y₀" => actual_joint_spectral_regularity
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
local notation "C₀" => actual_joint_wp_cut_source.2.2.2.2.1
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "K₀" => actualCanonicalWPCuts I₀ h₀

set_option maxHeartbeats 3100000 in
-- Reconcile the original cut labels, graph and actual spectral regularity.
/-- In the entire dense regime, every fixed positive rank is tight on scale S. -/
theorem actual_dense_initial_tightness (n : ℕ → ℕ) (hn : DenseGrowth n)
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ g in atTop,
      R < denseS P₀ g (n g) / 4 ∧
      MeasurableSet {X | R < denseS P₀ g (n g) *
        sourceDensePositiveQuarterRank W₀ γ₀ Y₀ g (n g) j X} ∧
      wpProbability G₀ g (n g)
        {X | R < denseS P₀ g (n g) * sourceDensePositiveQuarterRank W₀ γ₀ Y₀ g (n g) j X} ≤
          ENNReal.ofReal ε :=
  source_dense_positive_quarter_rank_S_tightness A₀ T₀ AC₀ K₀ B₀ W₀ γ₀ Y₀
    C₀ μ₀ actual_finite_puncture_negative_form n hn j ε hε

set_option maxHeartbeats 2800000 in
-- Evaluate the four moment estimates on the very same measured configuration.
/-- Ordered disjoint and nested pairs, normalized factorial moment and
concentration of the original count throughout the positive cubic crossover. -/
theorem actual_crossover_second_moment (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c) (hr : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 c)) :
    let μ g := wpProbability G₀ g (n g)
    let Z g (X : (G₀).Moduli g (n g) (fun _ => 0)) := (originalCrossoverCapCount H₀ X : ℝ)
    let m g := ∫ X, Z g X ∂μ g
    Tendsto m atTop atTop ∧
    Tendsto (fun g => originalCrossoverDisjointOrbitMean T₀ g (n g) / m g ^ 2)
      atTop (𝓝 1) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      (∫⁻ X, originalCrossoverNestedPathCount T₀ X ∂μ g) ≤
        ENNReal.ofReal (C * m g * crossoverCapLength g ^ 2)) ∧
    Tendsto (fun g => (∫ X, Z g X * (Z g X - 1) ∂μ g) / m g ^ 2) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun g =>
      (μ g).real {X | ε ≤ |Z g X / m g - 1|}) atTop (𝓝 0) := by
  intro μ Z m
  exact ⟨original_crossover_cap_count_mean_tendsto_atTop H₀ T₀ μ₀ n hn c hc hr,
    original_crossover_disjoint_orbit_mean_normalized T₀ μ₀ n hn c hc hr,
    original_crossover_nested_path_mean_le_cap_mean T₀ μ₀ n hn c hc hr,
    original_crossover_factorial_integral_normalized T₀ μ₀ C₀ n hn c hc hr,
    original_crossover_cap_count_concentration T₀ μ₀ C₀ n hn c hc hr⟩

open WP.V5.RawFibre WP.V5.Stage1.PointPrefix WP.V5.EndpointWaists
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.ActualSourceNoncompact WP.Geometry.HyperbolicCusps

set_option maxHeartbeats 3500000 in
-- The candidate and spectrum are indexed by the same random sample.
open scoped _root_.Classical in
/-- A fixed score radius yields the centered min–max comparison on the
original surface, with arbitrary positive prefix and error thresholds. -/
theorem actual_dense_centered_trials (n : ℕ → ℕ) (hw : CollapseWindow n)
    (hz : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (r : ℕ) (t : ℝ≥0) (ht : 0 < t) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ g in atTop, ∃ hs : Stable g (n g),
      let β := sourceCuspEquiv W₀ g (n g) hs
      let μ := wpProbability G₀ g (n g)
      μ {X | (ξ₀ g (n g) X).count ℝ≥0 (nnrealPrefixWindow t) < r} ≤
        μ {X | Fintype.card
          (NativeScoreCapCandidates A₀ (AC₀).complete_domain T₀ β X R (Ioc 1 2)) < r} +
        ENNReal.ofReal η := by
  obtain ⟨ε, b, Cₐ, Cₑ, Cₙ, U, hε, hb, hA, hE, hN, hU, hLocal⟩ :=
    joint_opening_local_bad_bound
  let p (g : ℕ) := if WP.Stable g (n g) then n g else 3
  have hSt (g : ℕ) : WP.Stable g (p g) := by
    dsimp only [p]
    split_ifs with hs
    · exact hs
    · unfold WP.Stable
      omega
  have hAgree : ∀ᶠ g in atTop, n g = p g := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact (ite_eq_left hs).symm
  have hp : CollapseWindow p := hw.congr' (hAgree.mono fun g hg => by simp only [hg])
  have hr : Tendsto (fun g => (p g:ℝ)/(g:ℝ)^3) atTop (𝓝 0) :=
    hz.congr' (hAgree.mono fun g hg => by simp only [hg])
  let β g := sourceCuspEquiv W₀ g (p g) (hSt g)
  have hLabels : ∀ g (hs : WP.Stable g (p g)),
      SourceLabelsAgree A₀ (AC₀).complete_domain (β g) W₀ hs :=
    fun g _ => sourceCuspEquiv_labels W₀ g (p g) (hSt g)
  have h := subcubic_fixed_score W₀ γ₀ (nativeP2SpectrumReadout W₀ γ₀ S₀ R₀) J₀ T₀ μ₀
    C₀ p β (collapseWindow_denseGrowth p hp) hp hr hLabels
    b Cₐ Cₑ Cₙ hb hA.le hE hN.le hε hU hLocal R hR r t ht η hη
  filter_upwards [h, hAgree] with g hbound hg
  rw [hg]
  exact ⟨hSt g, hbound⟩

set_option maxHeartbeats 4200000 in
-- The marked child witnesses and original spectral sample share the same actual cut.
/-- Equation P.3 for the actual physical count. The majorant goes to zero
without a tile-height error. Both its mean and the probability of any
physical rejection obey the same bound. -/
theorem actual_subcubic_physical_counts (n : ℕ → ℕ) (hw : CollapseWindow n)
    (hz : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) :
    ∃ b Cₐ Cₑ Cₙ : ℝ, 0 < b ∧ 0 < Cₐ ∧ 0 < Cₑ ∧ 0 < Cₙ ∧
      let bound (g m : ℕ) :=
        let K := (denseCollapseCutoffs P₀ g m).1
        ENNReal.ofReal (4 * R ^ 2 * (Cₙ * (K ^ (-1 / 6 : ℝ) * Real.log K)) +
          (R ^ 4 / 4) * (denseQ g m * areaMoment P₀ 4 (WP.RandomGeometry.primitiveSaddleX g m) /
            denseS P₀ g m ^ 4))
      Tendsto (fun g => bound g (n g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∃ hs : Stable g (n g),
        let β := sourceCuspEquiv W₀ g (n g) hs
        let μ := wpProbability G₀ g (n g)
        let K := (denseCollapseCutoffs P₀ g (n g)).1
        let L₀ := 2 * R * (denseCollapseCutoffs P₀ g (n g)).2.1
        let Y := (denseCollapseCutoffs P₀ g (n g)).2.2 + 2 + b⁻¹
        let a := ENNReal.ofReal (Cₐ * (Real.sqrt K + L₀))
        let e := ENNReal.ofReal (Cₑ * ((Real.log K)⁻¹ + L₀ ^ 2 * Y))
        let I := ↥(capScoreMarkIndices g (n g) (Icc (1 : ℝ) 2))
        let L := fun j : I => capScoreRadius P₀ g (n g) (j.val + 2) R
        let O := fun j : I => OriginalCapOrbit T₀ (g := g) (n := n g) (k := j.val + 2)
        ∃ F : ∀ j : I, ∀ o : O j,
            OriginalCapChildFamily T₀ (hc := (AC₀).complete_domain) (L j) β o,
          (∀ j o, PointwiseReindexedFamily A₀ (AC₀).complete_domain β
            ((T₀).cut o.val) (L j) W₀ J₀ ((T₀).cut_stable o.val) (F j o)) ∧
          let B := fun X : (G₀).Moduli g (n g) (fun _ => 0) =>
            ∑ j : I, ((nativeRejectedCapCandidates A₀ (AC₀).complete_domain T₀
              β (L j) X (j.val + 2) (F j) (fun o x =>
                physicalBadOpeningFibre J₀ ((T₀).cut o.val) ((T₀).cut_stable o.val)
                  (originalCapOrbitChild T₀ o) x a e)).card : ℝ≥0∞)
          AEMeasurable B μ ∧ (∫⁻ X, B X ∂μ) ≤ bound g (n g) ∧
            μ {X | 1 ≤ B X} ≤ bound g (n g) := by
  classical
  obtain ⟨ε, b, Cₐ, Cₑ, Cₙ, U, hε, hb, hA, hE, hN, hU, hLocal⟩ :=
    joint_opening_local_bad_bound
  let p (g : ℕ) := if WP.Stable g (n g) then n g else 3
  have hSt (g : ℕ) : WP.Stable g (p g) := by
    dsimp only [p]
    split_ifs with hs
    · exact hs
    · unfold WP.Stable
      omega
  have hAgree : ∀ᶠ g in atTop, n g = p g := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact (ite_eq_left hs).symm
  have hp : CollapseWindow p := hw.congr' (hAgree.mono fun g hg => by simp only [hg])
  have hr : Tendsto (fun g => (p g:ℝ)/(g:ℝ)^3) atTop (𝓝 0) :=
    hz.congr' (hAgree.mono fun g hg => by simp only [hg])
  let β g := sourceCuspEquiv W₀ g (p g) (hSt g)
  have hLabels : ∀ g (hs : WP.Stable g (p g)),
      SourceLabelsAgree A₀ (AC₀).complete_domain (β g) W₀ hs :=
    fun g _ => sourceCuspEquiv_labels W₀ g (p g) (hSt g)
  refine ⟨b, Cₐ, Cₑ, Cₙ, hb, hA, hE, hN, ?_⟩
  intro bound
  refine ⟨?_, ?_⟩
  · have hr₀ := original_subcubic_screen_mean_majorant_tendsto_zero
      P₀ n (collapseWindow_denseGrowth n hw) hw hz R Cₙ 0
    simp only [zero_div, add_zero] at hr₀
    exact hr₀
  · have h := subcubic_physical_mean W₀ J₀ T₀ μ₀ p β (collapseWindow_denseGrowth p hp)
      hp hr hLabels R b Cₐ Cₑ Cₙ hR hN.le hε hU hLocal
    filter_upwards [h, hAgree] with g hbound hg
    rw [hg]
    exact ⟨hSt g, hbound⟩

end WP.V5.GenuineChildCut
end
