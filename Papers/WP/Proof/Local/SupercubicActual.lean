import Papers.WP.Proof.Local.SupercubicGenus
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SupercubicQuantitative
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! The supercubic conclusions on the actual common WP moduli and their ranked Laplacians. -/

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

set_option maxHeartbeats 2600000 in
-- Match the canonical operator and cusp atlas on the common lift.
/-- The negative subspace input for the measured WP family in every stable type. -/
theorem actual_finite_puncture_negative_form : FinitePunctureNegativeFormBound W₀ γ₀ :=
  finite_puncture_negative_form W₀ γ₀

set_option maxHeartbeats 2600000 in
-- Identify the moduli in the spectral and intersection constructions.
/-- Count strictly below t with the zero mode included. -/
theorem actual_strict_count_including_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ (g n : ℕ) (hs : Stable g n) (_hn : 0 < n)
      (X : (G₀).Moduli g n (fun _ => 0)) (t : ℝ), 0 < t → t < 1 / 4 →
      ENNReal.ofReal (c * t * (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) / ((g : ℝ) + 1)) ≤
      1 + ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group
        (γ₀ g n hs X) {e | e.val < t} :=
  source_strict_count_including_zero W₀ γ₀

set_option maxHeartbeats 2600000 in
-- The full catalogue uses the same realized spectral geometry at every genus.
/-- Uniform fourth-root prefix estimate on the native scaled spectral measure. -/
theorem actual_supercubic_fourth_root_count
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ X : (G₀).Moduli g (n g) (fun _ => 0), j ≤
      (ξ₀ g (n g) X).count ℝ≥0 (nnrealPrefixWindow (Real.toNNReal
        (C * Real.sqrt (Real.sqrt ((g : ℝ) ^ 3 / (n g : ℝ)))))) :=
  native_fourth_root_count W₀ γ₀ S₀ R₀ n hn j

set_option maxHeartbeats 2600000 in
-- The prefix count is evaluated on the literal measured moduli.
/-- Every positive scaled threshold eventually contains any prescribed rank. -/
theorem actual_supercubic_scaled_levels_collapse
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop atTop)
    (j : ℕ) (M : ℝ≥0) (hM : 0 < M) :
    ∀ᶠ g in atTop, ∀ X : (G₀).Moduli g (n g) (fun _ => 0), j ≤
      (ξ₀ g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) :=
  native_supercubic_collapse W₀ γ₀ S₀ R₀ n hn hSuper j M hM

set_option maxHeartbeats 2600000 in
-- Both sides refer to the canonical WP probability on the same marked family.
/-- The original native spectral laws escape every compact set. -/
theorem actual_supercubic_no_compact_spectral_mass
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop atTop)
    (K : Set (PointMeasure ℝ≥0)) (hK : IsCompact K) :
    ∀ᶠ g in atTop, wpProbability G₀ g (n g) {X | ξ₀ g (n g) X ∈ K} = 0 :=
  native_supercubic_escape W₀ γ₀ S₀ R₀ n hn hSuper K hK


open WP.V5.Stage1.PruningCapScoreComparison WP.V5.DenseScales WP.V5.Task2.CriticalMoving.Next

local notation "P₀" => actualPsiTheory
  (Cutting.actual_boundary_from_three.mpr Sparse.Cubic.geometric_higher)
local notation "Y₀" => actual_joint_spectral_regularity

set_option maxHeartbeats 3000000 in
-- Match the realized scale and the positive catalogue on the common source.
/-- On every sample the fixed rank eventually lies below one quarter and
satisfies the stated deterministic fourth-root rate. -/
theorem actual_supercubic_rank_rate
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop atTop) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      ∀ X : (G₀).Moduli g (n g) (fun _ => 0),
        sourceDensePositiveQuarterRank W₀ γ₀ Y₀ g (n g) k X < 1 / 4 ∧
        supercriticalScale P₀ g (n g) * sourceDensePositiveQuarterRank W₀ γ₀ Y₀ g (n g) k X =
          (orderedPoint (sourceDenseSpectrumPointAg W₀ γ₀ Y₀ g (n g) X) k).toReal ∧
        supercriticalScale P₀ g (n g) * sourceDensePositiveQuarterRank W₀ γ₀ Y₀ g (n g) k X ≤
          C * Real.sqrt (Real.sqrt ((g : ℝ) ^ 3 / (n g : ℝ))) :=
  source_supercubic_microscopic_rank_rate W₀ γ₀ Y₀ actual_finite_puncture_negative_form
    n hn hSuper k

end WP.V5.GenuineChildCut
end
