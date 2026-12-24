import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvillePhase

/-! The two parts of the infinitesimal orthonormal coframe in horizontal gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)

local notation "a₀" => ver E 1
local notation "b₀" => ver E Complex.I
local notation "Z" => (ver E 1, ver E Complex.I)
variable {C} (A : Curvature C)



variable {p : E × ℂ} {φ : E × ℂ → ℝ} (J : E →L[ℝ] E) (v : E)

local notation "L₁" => lift Z (basePair J v) (asComplex φ)

theorem spin_derivative (hs : ContDiff ℝ ∞ φ) (h : Equation Z (asComplex φ) p) (w : ℂ) :
    dir (v, L₁ p) (dir (ver E (Complex.I * w)) φ) p +
      dir (ver E (Complex.I * rd (ver E w) L₁ p)) φ p =
      2 * (rd (ver E w) (dz Z L₁) p).im := by
  let g := dz Z (asComplex φ)
  have hg : SmoothAt g p := dz_smooth h.smooth _
  have hm : SmoothAt (fun y => w * g y) p := contDiffAt_const.mul hg
  have he : dir (ver E (Complex.I * w)) φ =
      fun y => -2 * imaginary (fun y => w * g y) y := funext (rotation_real hs w)
  have ht : ContDiff ℝ ∞ (imaginary (fun y => w * g y)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      (contDiffAt_const.mul (dz_smooth (asComplex_smooth hs.contDiffAt) _))
  rw [he,dir_const_mul ht,← rd_im hm,rd_const_mul hg,
    rotation_real hs,phase_derivative J v h]
  simp only [g,Complex.neg_im,Complex.add_im]
  ring

theorem coframe_derivative (hs : ContDiff ℝ ∞ φ) (h : Equation Z (asComplex φ) p) (w : ℂ) :
    rd (v, L₁ p) (root φ) p * w +
      root φ p * (rd (ver E w) L₁ p - Complex.I * (dz Z L₁ p).im * w) =
      root φ p * tangent J φ v p * conj w := by
  rw [root_deriv hs.contDiffAt,horizontal_metric J v hs h,rd_fibre]
  change _ = root φ p * dz (mirror Z) L₁ p * conj w
  push_cast
  have he : dz Z L₁ p = ((dz Z L₁ p).re : ℂ) + (dz Z L₁ p).im * Complex.I := by simp
  linear_combination root φ p * w * he

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
