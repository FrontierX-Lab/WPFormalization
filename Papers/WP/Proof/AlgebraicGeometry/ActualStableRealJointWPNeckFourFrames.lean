import Papers.WP.Proof.Geometry.BasedDisplacement
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSmallStep

/-! Four explicit changes of frame force growth of the displacement on a bounded disk. -/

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

private def upper (s : ℝ) : SL₂ := ⟨!![1,s;0,1],by simp [Matrix.det_fin_two]⟩
private def lower (s : ℝ) : SL₂ := ⟨!![1,0;s,1],by simp [Matrix.det_fin_two]⟩

private theorem four_frames (A : SL₂) (s : ℝ) (hs : 2 ≤ s ^ 2) :
    (s ^ 2 + 4) * symmetricSize A ≤
      symmetricSize (upper s * A * upper (-s)) +
      symmetricSize (upper (-s) * A * upper s) +
      symmetricSize (lower s * A * lower (-s)) +
      symmetricSize (lower (-s) * A * lower s) := by
  rw [← sub_nonneg]
  have hp : 0 ≤ s ^ 2 / 4 * (3 * (A 0 0 - A 1 1)^2 + 5 * (A 0 1 - A 1 0)^2 +
      (2 * s ^ 2 - 2) * ((A 0 1)^2 + (A 1 0)^2)) := by
    have : 0 ≤ 2 * s ^ 2 - 2 := by linarith
    positivity
  convert hp using 1
  simp [symmetricSize, upper, lower, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem frame_act (A P Q : SL₂) (hq : P * Q = 1) :
    Real.cosh (dist (Q • o₀) (A • Q • o₀)) = 1 + 2 * symmetricSize (P * A * Q) := by
  rw [← (isometry_smul ℍ P).dist_eq,← mul_smul,hq,one_smul,← mul_smul,← mul_smul,
    cosh_dist_I_smul]

theorem four_tests {δ B s : ℝ} (hd : 0 < δ)
    (hs : 2 ≤ s ^ 2) (hb : 8 * Real.cosh B < s ^ 2 * (Real.cosh δ - 1)) :
    ∃ R : ℝ, ∀ A : SL₂, δ ≤ dist o₀ (A • o₀) →
      ∃ y ∈ closedBall o₀ R, B < dist y (A • y) := by
  let R := max (max (dist (upper s • o₀) o₀) (dist (upper (-s) • o₀) o₀))
    (max (dist (lower s • o₀) o₀) (dist (lower (-s) • o₀) o₀))
  refine ⟨R, fun A ha => ?_⟩
  by_contra! hn
  have h₀ (P Q : SL₂) (he : P * Q = 1) (hq : dist (Q • o₀) o₀ ≤ R) :
      1 + 2 * symmetricSize (P * A * Q) ≤ Real.cosh B := by
    rw [← frame_act _ _ _ he]
    exact Real.cosh_le_cosh.mpr
      ((abs_of_nonneg dist_nonneg).trans_le ((hn _ (mem_closedBall.mpr hq)).trans (le_abs_self _)))
  have h₁ := h₀ (upper s) (upper (-s)) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper,Matrix.mul_apply,Fin.sum_univ_two])
    ((le_max_right _ _).trans (le_max_left _ _))
  have h₂ := h₀ (upper (-s)) (upper s) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper,Matrix.mul_apply,Fin.sum_univ_two])
    ((le_max_left _ _).trans (le_max_left _ _))
  have h₃ := h₀ (lower s) (lower (-s)) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lower,Matrix.mul_apply,Fin.sum_univ_two])
    ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ := h₀ (lower (-s)) (lower s) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lower,Matrix.mul_apply,Fin.sum_univ_two])
    ((le_max_left _ _).trans (le_max_right _ _))
  have h₅ : Real.cosh δ ≤ 1 + 2 * symmetricSize A := by
    rw [← cosh_dist_I_smul]
    exact Real.cosh_le_cosh.mpr (by rwa [abs_of_pos hd,abs_of_nonneg dist_nonneg])
  linarith [mul_le_mul_of_nonneg_left h₅ (sq_nonneg s),four_frames A s hs,
    symmetricSize_nonneg A,Real.cosh_pos B]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
