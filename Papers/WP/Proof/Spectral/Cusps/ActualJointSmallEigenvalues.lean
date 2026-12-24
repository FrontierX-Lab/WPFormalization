import Papers.WP.Proof.Spectral.Cusps.ActualShenWuVanishingGap
import Papers.WP.Proof.Spectral.Cusps.ActualShortPantsPositiveRank
import Papers.WP.Proof.Spectral.Cusps.ActualShortPantsPositiveWP
import Papers.WP.Proof.Spectral.Cusps.ActualManyResidualWP
import Papers.WP.Proof.Spectral.Cusps.ActualManyResidualWPAllGenus
import Papers.WP.Proof.Spectral.Cusps.PantsCanonicalRanked
import Papers.WP.Proof.Spectral.Cusps.ActualSpectralSplit

/-! Small eigenvalues for the canonical WP probability and its actual lifted Laplacian. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.V5.GenuineChildCut WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.RandomGeometry
open WP.V5.Task2.ShortCurves
open Filter Set MeasureTheory
open scoped _root_.Topology ENNReal

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "C₀" => actual_joint_wp_cut_source.2.2.2.2.1
local notation "A₀" => actual_joint_wp_cut_source.2.2.1
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1

local notation "μ₀" => actual_joint_wp_cut_source.2.2.2.2.2.1

namespace WP.V5.Spectral.ShortPantsResidual

private theorem joint_positive_eigenspace_split : SourcePositiveEigenspaceSplit W₀ γ₀ := by
  intro g n hs X lam hlam
  exact Cusps.actual_low_eigenspace_split ((literalCuspData W₀ γ₀).atlas g n hs X)
    (γ₀ g n hs X) lam ⟨hlam.1.le, hlam.2⟩

set_option maxHeartbeats 2300000 in
-- Match the canonical cut data with the measured source lift.
theorem joint_wp_vanishing_spectral_gap_original :
    ∀ (n : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) (e : ℝ)
      (_he : 0 < e), Tendsto (fun g => (wpProbability (G₀) g (n g)).real {X |
      sourceHasPositiveEigenvalueBelow T₀ A₀ W₀ γ₀ g (n g) X e}) atTop (𝓝 1) :=
  wp_vanishing_spectral_gap_original T₀ C₀ μ₀ R₀ A₀ K₀ W₀ γ₀

set_option maxHeartbeats 2300000 in
-- Match the canonical cut data with the measured source lift.
theorem joint_wp_shenWu_length_pants_at_least :
    ∀ (k : ℕ) (n : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop),
      Tendsto (fun g => (wpProbability (G₀) g (n g)).real {X | k ≤ (H₀).pantsCount X
      (shenWuLength n g)}) atTop (𝓝 1) :=
  wp_shenWu_length_pants_at_least T₀ C₀ μ₀

set_option maxHeartbeats 2300000 in
-- Match the canonical cut data with the measured source lift.
theorem joint_wp_many_small_positive_shrinking_eigenvalues :
    ∀ (n j : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) (_hj :
      Tendsto j atTop atTop) (_hSmall : Tendsto (fun g => (j g : ℝ) / WP.pantsScale g (n g))
      atTop (𝓝 0)), Tendsto (fun g => (wpProbability (G₀) g (n g)).real {X | ∃ ell,
      sourcePositiveEigenvalueAtRank W₀ γ₀ g (n g) (j g) X = some ell ∧ ell ≤ 12 * Real.sqrt ((j
      g : ℝ) / WP.pantsScale g (n g))}) atTop (𝓝 1) :=
  wp_many_small_positive_shrinking_eigenvalues T₀ R₀ C₀ A₀ K₀ W₀ γ₀ μ₀

set_option maxHeartbeats 2300000 in
-- Match the canonical cut data with the measured source lift.
theorem joint_wp_many_small_positive_fixed_threshold :
    ∀ (n : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) (e : ℝ)
      (_he : 0 < e) (_heq : e < 1 / 4), Tendsto (fun g => (wpProbability (G₀) g (n g)).real {X |
      (e^2/576)*WP.pantsScale g (n g) ≤ (sourcePositiveLowMeasure W₀ γ₀ g (n g) X {x | x.val <
      e}).toReal}) atTop (𝓝 1) :=
  wp_many_small_positive_fixed_threshold T₀ R₀ C₀ A₀ K₀ W₀ γ₀ μ₀

set_option maxHeartbeats 2300000 in
-- Match the canonical cut data with the measured source lift.
theorem joint_wp_many_small_positive_original_all_genera :
    ∀ (a : ℝ) (_ha : 0 < a) (e : ℝ) (_he : 0 < e) (_heq : e < 1 / 4), ∃ c : ℝ, 0 < c ∧ ∀ gs ns :
      ℕ → ℕ, Tendsto ns atTop atTop → (∀ᶠ i in atTop, (gs i : ℝ) ≤ a * ns i) → Tendsto (fun i =>
      (wpProbability (G₀) (gs i) (ns i)).real {X | c * (2 * (gs i : ℝ) + ns i - 2) ≤
      (sourcePositiveLowMeasure W₀ γ₀ (gs i) (ns i) X {x | x.val < e}).toReal}) atTop (𝓝 1) :=
  wp_many_small_positive_original_all_genera T₀ R₀ C₀ A₀ K₀ W₀ γ₀ μ₀

set_option maxHeartbeats 2300000 in
-- Match the canonical cut data with the measured source lift.
theorem joint_wp_many_small_residual_original_growing_genus :
    ∀ (n : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) (e : ℝ)
      (_he : 0 < e) (_heq : e < 1 / 4), Tendsto (fun g => (wpProbability (G₀) g (n g)).real {X |
      WP.pantsScale g (n g) * residualLengthThreshold e ^ 2 / 4 ≤ sourceResidualPantsCount W₀ γ₀
      g (n g) X e}) atTop (𝓝 1) :=
  wp_many_small_residual_original_growing_genus T₀ R₀ C₀ A₀ K₀ W₀ γ₀
    joint_positive_eigenspace_split μ₀

set_option maxHeartbeats 2300000 in
-- Match the canonical cut data with the measured source lift.
theorem joint_wp_many_small_residual_original_all_genera :
    ∀ (a : ℝ) (_ha : 0 < a) (e : ℝ) (_he : 0 < e) (_heq : e < 1 / 4), ∃ d : ℝ, 0 < d ∧ ∀ gs ns :
      ℕ → ℕ, Tendsto ns atTop atTop → (∀ᶠ i in atTop, (gs i : ℝ) ≤ a * ns i) → Tendsto (fun i =>
      (wpProbability (G₀) (gs i) (ns i)).real {X | d * (2 * (gs i : ℝ) + ns i - 2) ≤
      sourceResidualPantsCount W₀ γ₀ (gs i) (ns i) X e}) atTop (𝓝 1) :=
  wp_many_small_residual_original_all_genera T₀ R₀ C₀ A₀ K₀ W₀ γ₀
    joint_positive_eigenspace_split μ₀

end WP.V5.Spectral.ShortPantsResidual
