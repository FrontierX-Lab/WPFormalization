import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusPick
import Papers.WP.Proof.Geometry.Classical.ParabolicCoreTail
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCell

/-! The equality case for one nontrivial disk radius and its metric normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0

local notation "B₁" => Metric.ball (0 : ℂ) 1
local notation "I₀" => UpperHalfPlane.I

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.ParabolicCoreTailClassical


theorem rigid_segment {f : ℂ → ℂ} (hf : Physical.Disc.FixesCentre f)
    {w : ℂ} (hw : w ∈ B₁) (hw' : w ≠ 0) (hn : ‖f w‖ = ‖w‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ B₁, f z = z * c := by
  have hh : ‖dslope f 0 w‖ = 1 / 1 := by
    rw [dslope_of_ne _ hw', slope_def_field, hf.2.2, sub_zero, sub_zero,
      norm_div, hn, div_self (norm_ne_zero_iff.mpr hw'), div_one]
  have hm : Set.MapsTo f B₁ (closedBall (f 0) 1) := by
    rw [hf.2.2]
    exact hf.2.1.mono_right ball_subset_closedBall
  have ha := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf.1 hm hw hh
  refine ⟨_, hh.trans (div_one _), fun z hz => ?_⟩
  simpa only [hf.2.2, sub_zero, zero_add, smul_eq_mul] using ha hz

theorem same_cayley_norm (z w : ℍ) (h : dist I₀ z = dist I₀ w) :
    ‖cayley z‖ = ‖cayley w‖ := by
  have he := cayley_distance z
  rw [h,← cayley_distance w] at he
  have hh := mul_right_cancel₀ (show Real.cosh (dist I₀ w) + 1 ≠ 0 by positivity) he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
