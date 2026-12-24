import Papers.WP.Proof.Local.DenseAssembly
import Papers.WP.Proof.Local.ParabolicMean.Source
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalCuspZeroScale
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningLocalBadBound
import Mathlib.MeasureTheory.Measure.Tight

/-! The dense logarithmic window on the given family of actual WP moduli.
Each compact set has vanishing spectral mass and the image laws fail tightness
along every subsequence. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.DenseCapCount

/-- If every compact set loses mass, no subsequence of the pushed-forward
laws is tight. No measurability of an arbitrary compact set is needed. -/
theorem no_tight_spectral_subsequence {X : ℕ → Type*} [∀ g, MeasurableSpace (X g)]
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    (μ : ∀ g, Measure (X g)) (f : ∀ g, X g → Y)
    (hμ : ∀ᶠ g in atTop, μ g univ = 1) (hf : ∀ g, Measurable (f g))
    (hK : ∀ K : Set Y, IsCompact K →
      Tendsto (fun g => μ g {x | f g x ∈ K}) atTop (𝓝 0))
    (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
    ¬IsTightMeasureSet (range fun j => (μ (a j)).map (f (a j))) := by
  intro hT
  let δ := ENNReal.ofReal (1/3)
  have hd : 0 < δ := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨K, hComp, hBound⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT δ hd
  obtain ⟨j, hj, hM⟩ :=
    ((ha.eventually hμ).and (((hK K hComp).comp ha).eventually_lt_const hd)).exists
  let A := f (a j) ⁻¹' K
  have hc : μ (a j) Aᶜ ≤ δ :=
    (Measure.le_map_apply (hf (a j)).aemeasurable Kᶜ).trans (hBound _ (mem_range_self j))
  have hδ : δ + δ < 1 := by
    unfold δ
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  apply hδ.not_ge
  calc
    (1 : ℝ≥0∞) = μ (a j) (A ∪ Aᶜ) := by rw [union_compl_self, hj]
    _ ≤ μ (a j) A + μ (a j) Aᶜ := measure_union_le _ _
    _ ≤ δ + δ := add_le_add hM.le hc

end WP.V5.DenseCapCount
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

set_option maxHeartbeats 3800000 in
-- The same labelled source occurs in the cut, integration and spectral packages.
/-- The two sample-level conclusions on the literal WP surface. -/
theorem actual_dense_collapse (n : ℕ → ℕ) (hw : CollapseWindow n) :
    (∀ (k : ℕ) (e : ℝ), 0 < e → Tendsto (fun g => wpProbability G₀ g (n g)
      {X | e < |supercriticalScale P₀ g (n g) *
        sourceDensePositiveQuarterRank W₀ γ₀ Y₀ g (n g) k X|}) atTop (𝓝 0)) ∧
    (∀ K : Set (PointMeasure ℝ≥0), IsCompact K →
      Tendsto (fun g => wpProbability G₀ g (n g)
        {X | sourceDenseSpectrumPointAg W₀ γ₀ Y₀ g (n g) X ∈ K}) atTop (𝓝 0)) := by
  obtain ⟨ε, b, Cₐ, Cₑ, Cₙ, U, hε, hb, hA, hE, hN, hU, hLocal⟩ :=
    joint_opening_local_bad_bound
  exact dense_collapse_from_opening T₀ W₀ γ₀ Y₀ J₀ μ₀ C₀
    b Cₐ Cₑ Cₙ hb hA.le hE hN.le hε hU hLocal n hw

set_option maxHeartbeats 3100000 in
-- Resolve both spectral packages on the common lift.
/-- Theorem 18.1 on the native full positive subquarter spectrum.
The zero-based index k denotes the positive rank k+1. -/
theorem actual_native_dense_collapse (n : ℕ → ℕ) (hw : CollapseWindow n) :
    (∀ (k : ℕ) (e : ℝ), 0 < e → Tendsto (fun g => wpProbability G₀ g (n g)
      {X | e < |supercriticalScale P₀ g (n g) *
        nativeDensePositiveQuarterRank W₀ γ₀ S₀ R₀ g (n g) k X|}) atTop (𝓝 0)) ∧
    (∀ K : Set (PointMeasure ℝ≥0), IsCompact K →
      Tendsto (fun g => wpProbability G₀ g (n g) {X | ξ₀ g (n g) X ∈ K}) atTop (𝓝 0)) := by
  simp_rw [native_dense_positive_quarter_rank_eq W₀ γ₀ S₀ R₀ Y₀,
    native_source_spectrum_point_Ag_eq W₀ γ₀ S₀ R₀ Y₀]
  exact actual_dense_collapse n hw

set_option maxHeartbeats 2400000 in
-- Transport the full level catalogue through the canonical probability law.
/-- The spectral laws are not tight along any sequence satisfying the dense window. -/
theorem actual_dense_laws_not_tight (n : ℕ → ℕ) (hw : CollapseWindow n)
    (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
    ¬IsTightMeasureSet (range fun j =>
      (wpProbability G₀ (a j) (n (a j))).map (ξ₀ (a j) (n (a j)))) := by
  refine no_tight_spectral_subsequence (fun g => wpProbability G₀ g (n g))
    (fun g => ξ₀ g (n g)) ?_ (fun g =>
      native_source_spectrum_point_Ag_measurable W₀ γ₀ S₀ R₀ g (n g))
    (actual_native_dense_collapse n hw).2 a ha
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
  let := source_wp_probability (G := G₀) g (n g) (by unfold WP.Stable; omega)
  exact measure_univ

set_option maxHeartbeats 2600000 in
-- Compare the canonical ranks with the observed strict positive catalogue.
/-- Each fixed scaled closed prefix contains arbitrarily many positive
levels in probability, including along sequences with no cubic ratio limit. -/
theorem actual_native_dense_prefix (n : ℕ → ℕ) (hw : CollapseWindow n)
    (r : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun g => wpProbability G₀ g (n g)
      {X | (ξ₀ g (n g) X).count ℝ≥0 (nnrealPrefixWindow t) < r})
      atTop (𝓝 0) := by
  have hn := collapseWindow_denseGrowth n hw
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hS := (actual_cusp_zero_microscopic_scale P₀ n hn).1
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hA : Tendsto (fun g => supercriticalScale P₀ g (n g)) atTop atTop := by
    have h := (actual_scale_quotient_tendsto P₀ n hn₂).pos_mul_atTop hP hS
    apply h.congr'
    filter_upwards [hS.eventually_gt_atTop 0] with g hg
    exact div_mul_cancel₀ _ hg.ne'
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hRank := (actual_dense_collapse n hw).1 r t ht'
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  filter_upwards [hRank.eventually_lt_const he, hA.eventually_gt_atTop ((t : ℝ) * 4)]
    with g hg hLarge
  refine (measure_mono ?_).trans hg.le
  intro X hX
  change (ξ₀ g (n g) X).count ℝ≥0 (nnrealPrefixWindow t) < r at hX
  rw [native_source_spectrum_point_Ag_eq W₀ γ₀ S₀ R₀ Y₀] at hX
  change (t : ℝ) < |supercriticalScale P₀ g (n g) *
    sourceDensePositiveQuarterRank W₀ γ₀ Y₀ g (n g) r X|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  apply lt_of_not_ge
  intro h
  have hCount := (source_dense_positive_quarter_rank_prefix_iff W₀ γ₀ Y₀ g (n g) r X
    (by linarith only [ht', hLarge]) t ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr hLarge)).mp h
  exact hCount.not_ge hX.le

end WP.V5.GenuineChildCut
end
