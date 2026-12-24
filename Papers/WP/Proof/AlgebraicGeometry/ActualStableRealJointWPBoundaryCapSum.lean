import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryCap

/-! Taking real traces of finite linear combinations of smooth scalar functions. -/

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

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

open Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {f : Model d → ℂ}

theorem dir_smooth {s : E → ℝ} (h : ContDiffAt ℝ ∞ s x) (u : E) :
    ContDiffAt ℝ ∞ (dir u s) x :=
  (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const

theorem dir_sum_at {ι : Type} [Fintype ι] {s : ι → E → ℝ}
    (h : ∀ j, ContDiffAt ℝ ∞ (s j) x) (u : E) :
    dir u (fun y => ∑ j, s j y) x = ∑ j, dir u (s j) x := by
  rw [dir, fderiv_fun_sum (A := s) (fun j _ => (h j).differentiableAt (by simp)),
    _root_.sum_apply]
  rfl

theorem second_sum_at {ι : Type} [Fintype ι] {s : ι → E → ℝ}
    (h : ∀ᶠ y in 𝓝 x, ∀ j, ContDiffAt ℝ ∞ (s j) y) (u : E) :
    dir u (dir u (fun y => ∑ j, s j y)) x = ∑ j, dir u (dir u (s j)) x := by
  have he : dir u (fun y => ∑ j, s j y) =ᶠ[𝓝 x] fun y => ∑ j, dir u (s j) y :=
    h.mono fun _ hy => dir_sum_at hy u
  rw [dir, he.fderiv_eq]
  exact dir_sum_at (s := fun j => dir u (s j))
    (fun j => dir_smooth (h.self_of_nhds j) u) u

theorem second_const_mul {s : E → ℝ} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ s y) (a : ℝ) (u : E) :
    dir u (dir u (fun y => a * s y)) x = a * dir u (dir u s) x := by
  have he : dir u (fun y => a * s y) =ᶠ[𝓝 x] fun y => a * dir u s y := by
    filter_upwards [h] with y hy
    rw [dir, ((hy.differentiableAt (by simp)).hasFDerivAt.const_mul a).fderiv]
    rfl
  rw [dir, he.fderiv_eq, (((dir_smooth h.self_of_nhds u).differentiableAt
    (by simp)).hasFDerivAt.const_mul a).fderiv]
  rfl

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
