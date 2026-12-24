import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSemipositiveEnergy

/-! A bounded scalar controls its Levi form and the square of its first derivative. -/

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


open ContinuousAlternatingMap
namespace Boundary

variable {d : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge
open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
local notation "J" => SmoothCurves.rotation d
variable {f : RealModel d → ℝ} {x : RealModel d}

def tilt (B : ℝ) (f : E → ℝ) (x : E) := -((B + 1 - f x) ^ 2) / 2

theorem tilt_first {B : ℝ} (hf : DifferentiableAt ℝ f x) (u : E) :
    dir u (tilt B f) x = flux (fun _ => 1) f B u x := by
  have h := ((hf.hasFDerivAt.const_sub (B + 1)).pow 2).const_mul (-(1/2 : ℝ))
  have he : tilt B f = fun y => -(1/2 : ℝ) * (B + 1 - f y) ^ 2 := by
    funext y
    unfold tilt
    ring
  rw [he,dir,h.fderiv]
  simp [flux,dir]
  ring

theorem tilt_second {B : ℝ} (hf : ContDiffAt ℝ ∞ f x) (u : E) :
    dir u (dir u (tilt B f)) x =
      -(dir u f x ^ 2) + (B + 1 - f x) * dir u (dir u f) x := by
  have he : dir u (tilt B f) =ᶠ[𝓝 x] flux (fun _ => 1) f B u := by
    filter_upwards [(hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy
    exact tilt_first (hy.differentiableAt (by simp)) _
  have h := flux_derivative (contDiff_const (c := (1 : ℝ))) hf B u
  have hz : dir u (fun _ => 1) x = 0 := by simp [dir]
  rw [hz] at h
  rw [dir, he.fderiv_eq]
  simpa only [dir,mul_zero,zero_mul,zero_sub,one_pow,one_mul] using h

theorem tilt_burden {B : ℝ} (hf : ContDiffAt ℝ ∞ f x) (hb : ‖f x‖ ≤ B) (u v : E)
    (ht : dir u (dir u f) x + dir v (dir v f) x ≤ 0) :
    dir u (dir u (tilt B f)) x + dir v (dir v (tilt B f)) x ≤ -(burden f u v x) := by
  rw [tilt_second hf, tilt_second hf, burden]
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((le_abs_self (f x)).trans hb)) ht
  linarith only [h]

theorem tilt_bound {B : ℝ} (hb : ‖f x‖ ≤ B) :
    ‖tilt B f x‖ ≤ (2 * B + 1) ^ 2 / 2 := by
  rw [tilt,norm_div,norm_neg,norm_pow,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.norm_eq_abs,abs_le] at hb
  gcongr
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
