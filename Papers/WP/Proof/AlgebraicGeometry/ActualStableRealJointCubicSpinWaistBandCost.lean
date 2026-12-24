import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistRise
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistLocalPower

/-! Absolute majorant for the five terms in the band comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)

private theorem waist_rise_pair {m A b v u : ℝ}
    (hm : 0 < m) (hv : ‖v‖ * m ^ 2 ≤ A) (hu : ‖u‖ ≤ m ^ 2 * b) : ‖v * u‖ ≤ A * b := by
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hu) (sq_pos_of_pos hm)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv hb

theorem waist_band_cost {m A B C w e u v L P X Y Z bx by' bz : ℝ}
    (hm : 0 < m) (hw : ‖w‖ ≤ B)
    (he : ‖e‖ ≤ m ^ 2 * C)
    (hu : ‖u‖ * m ^ 2 ≤ A) (hv : ‖v‖ * m ^ 2 ≤ A)
    (hx : ‖X‖ ≤ m ^ 2 * bx) (hy : ‖Y‖ ≤ m ^ 2 * by') (hz : ‖Z‖ ≤ m ^ 2 * bz) :
    ‖w * (e * (v * L - u * P) - u * X + (v * Y - 2 * u * Z))‖ ≤
      A * C * ‖w * L‖ + A * C * ‖w * -P‖ +
        B * (A * bx + (A * by' + 2 * (A * bz))) := by
  have hx' := waist_rise_pair hm hu hx
  have hy' := waist_rise_pair hm hv hy
  have hz' := waist_rise_pair hm hu hz
  rw [show w * (e * (v * L - u * P) - u * X + (v * Y - 2 * u * Z)) =
      (v * e) * (w * L) + (u * e) * (w * -P) +
        w * (-(u * X) + (v * Y - 2 * (u * Z))) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (waist_rise_pair hm hv he) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (waist_rise_pair hm hu he) (norm_nonneg _)
  rw [norm_mul]
  refine mul_le_mul hw ?_ (norm_nonneg _) ((norm_nonneg _).trans hw)
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hx') ?_)
  refine (norm_sub_le _ _).trans (add_le_add hy' ?_)
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hz' zero_le_two

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
