import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlux

/-! Directional gradient and trace control via a compactly supported flux. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f η : E → ℝ} {s : Set E} {x : E} {B : ℝ}


theorem flux_derivative (he : ContDiff ℝ ∞ η) (hf : ContDiffAt ℝ ∞ f x)
    (B : ℝ) (u : E) :
    dir u (flux η f B u) x =
      2 * η x * dir u η x * (B + 1 - f x) * dir u f x -
        η x ^ 2 * dir u f x ^ 2 + η x ^ 2 * (B + 1 - f x) * dir u (dir u f) x := by
  have hd : ContDiffAt ℝ ∞ (dir u f) x :=
    (hf.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const
  have h := (((he.differentiable (by simp) x).hasFDerivAt.pow 2).fun_mul
    ((hf.differentiableAt (by simp)).hasFDerivAt.const_sub (B + 1))).fun_mul
      (hd.differentiableAt (by simp)).hasFDerivAt
  unfold flux
  rw [dir]
  rw [h.fderiv]
  simp [dir]
  ring

def burden (f : E → ℝ) (u v x : E) : ℝ :=
  dir u f x ^ 2 + dir v f x ^ 2 - (dir u (dir u f) x + dir v (dir v f) x)

theorem burden_nonneg {u v : E}
    (ht : dir u (dir u f) x + dir v (dir v f) x ≤ 0) :
    0 ≤ burden f u v x := sub_nonneg.mpr (ht.trans (by positivity))

theorem flux_point (he : ContDiff ℝ ∞ η) (hf : ContDiffAt ℝ ∞ f x)
    (hb : ‖f x‖ ≤ B) (u v : E) (ht : dir u (dir u f) x + dir v (dir v f) x ≤ 0)
    {r : ℝ} (hr : ‖fderiv ℝ η x‖ ^ 2 ≤ r) :
    η x ^ 2 * burden f u v x ≤
      4 * (2 * B + 1) ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) * r -
        2 * (dir u (flux η f B u) x + dir v (flux η f B v) x) := by
  rw [Real.norm_eq_abs, abs_le] at hb
  have hm (w : E) :
      (B + 1 - f x) ^ 2 * dir w η x ^ 2 ≤ (2 * B + 1) ^ 2 * (r * ‖w‖ ^ 2) := by
    have hw : dir w η x ^ 2 ≤ r * ‖w‖ ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      refine (pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ η x).le_opNorm w) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) hw
      (sq_nonneg _) (sq_nonneg _)
  rw [flux_derivative he hf, flux_derivative he hf]
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg (η x)) (show 0 ≤ 2 * (B + 1 - f x) - 1 by linarith)) ht
  unfold burden
  linarith only [hn, hm u, hm v,
    sq_nonneg (η x * dir u f x - 2 * (B + 1 - f x) * dir u η x),
    sq_nonneg (η x * dir v f x - 2 * (B + 1 - f x) * dir v η x)]

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
