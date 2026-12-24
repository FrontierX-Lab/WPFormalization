import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspShellBounds

/-! Product rule for the oriented planar curvature operator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}


theorem paired_dir (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (b : ℂ) :
    dir b (dir b (f * g)) z = dir b (dir b f) z * g z + f z * dir b (dir b g) z +
      2 * dir b f z * dir b g z := by
  have he : dir b (f * g) = dir b f * g + f * dir b g :=
    funext fun t => dir_mul hf hg b t
  have h₁ : ContDiff ℝ ∞ (dir b f * g) := (smooth_dir hf b).mul hg
  have h₂ : ContDiff ℝ ∞ (f * dir b g) := hf.mul (smooth_dir hg b)
  rw [he, dir_add h₁ h₂, Pi.add_apply,
    dir_mul (smooth_dir hf _) hg, dir_mul hf (smooth_dir hg _)]
  ring

theorem product_dd (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dd (f * g) z = dd f z * g z + f z * dd g z +
      (-(4 * π)⁻¹ * 2) * (dir 1 f z * dir 1 g z + dir Complex.I f z * dir Complex.I g z) := by
  rw [dd_formula (f := f * g) (hf.mul hg).contDiffAt, paired_dir hf hg, paired_dir hf hg,
    dd_formula hf.contDiffAt, dd_formula hg.contDiffAt]
  ring

theorem dir_cont {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (b : ℂ) :
    ContDiffAt ℝ ∞ (dir b f) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem dd_cont {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (dd f) z :=
  contDiffAt_const.mul ((dir_cont (dir_cont hf _) _).sub (dir_cont (dir_cont hf _) _))

theorem dd_outside (h : z ∉ tsupport f) : dd f z = 0 := by
  rw [dd, Relative.congr _ (notMem_tsupport_iff_eventuallyEq.mp h)]
  unfold hessian dir
  simp

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
