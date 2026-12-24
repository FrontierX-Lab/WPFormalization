import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckFourFrames

/-! A uniform radius within which a prescribed lower displacement can be amplified. -/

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



open Metric WP.Geometry.HyperbolicMargulis
local notation "SL₂" => SL(2, ℝ)
local notation "o₀" => UpperHalfPlane.I

theorem greater_displacement {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∃ R : ℝ, ∀ (A : SL₂) (z : ℍ), δ ≤ dist z (A • z) →
      ∃ y ∈ closedBall z R, B < dist y (A • y) := by
  have hpos := sub_pos.mpr (Real.one_lt_cosh.mpr hd.ne')
  obtain ⟨s,hs,ht⟩ := exists_gt (max 2 (8 * Real.cosh B / (Real.cosh δ - 1))) |>.imp
    (fun _ he => max_lt_iff.mp he)
  have h₂ : 2 ≤ s ^ 2 := by nlinarith
  have hb := (div_lt_iff₀ hpos).mp ht
  obtain ⟨R,hR⟩ := four_tests hd h₂ (lt_of_lt_of_le hb
    (mul_le_mul_of_nonneg_right (show s ≤ s ^ 2 by nlinarith) hpos.le))
  refine ⟨R,fun A z hz => ?_⟩
  let P := z.toSL2R
  have hp : P • o₀ = z := UpperHalfPlane.toSL2R_smul_I z
  have he (y : ℍ) :
      dist y ((P⁻¹ * A * P) • y) = dist (P • y) (A • P • y) := by
    rw [← (isometry_smul ℍ P).dist_eq y, mul_smul, mul_smul, smul_inv_smul]
  obtain ⟨y,hy,hy'⟩ := hR (P⁻¹ * A * P) (by rw [he,hp]; exact hz)
  refine ⟨P • y,?_,hy'.trans_eq (he y)⟩
  rw [mem_closedBall,← hp,(isometry_smul ℍ P).dist_eq]
  exact mem_closedBall.mp hy

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
