import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryLogDepth

/-! Concavity of the bounded iterated logarithm furnishes a negative second derivative. -/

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

def ceiling (t : ℝ) := 1 + Real.log t
def cap (t : ℝ) := -(ceiling t)⁻¹
def capSlope (t : ℝ) := (t * ceiling t ^ 2)⁻¹
def capSecond (t : ℝ) := -(ceiling t ^ 2 + 2 * ceiling t) / (t * ceiling t ^ 2) ^ 2

variable {t : ℝ}

theorem ceiling_pos (ht : 1 < t) : 0 < ceiling t := by
  exact add_pos one_pos (Real.log_pos ht)

theorem cap_smooth (ht : 1 < t) : ContDiffAt ℝ ∞ cap t :=
  ((contDiffAt_const.add (contDiffAt_id.log (zero_lt_one.trans ht).ne')).inv
    (ceiling_pos ht).ne').neg

theorem cap_small (ht : 1 < t) : ‖cap t‖ ≤ 1 := by
  rw [cap,norm_neg,norm_inv,Real.norm_of_nonneg (ceiling_pos ht).le]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.log_pos ht).le)

theorem cap_derivative (ht : 1 < t) : HasDerivAt cap (capSlope t) t := by
  have hp := zero_lt_one.trans ht
  have hc : HasDerivAt ceiling t⁻¹ t := (Real.hasDerivAt_log hp.ne').const_add 1
  convert (hc.inv (ceiling_pos ht).ne').neg using 1
  · rfl
  rw [capSlope, mul_inv]
  ring

theorem slope_derivative (ht : 1 < t) : HasDerivAt capSlope (capSecond t) t := by
  have hp := zero_lt_one.trans ht
  have hc : HasDerivAt ceiling t⁻¹ t := (Real.hasDerivAt_log hp.ne').const_add 1
  have hd : HasDerivAt (fun x => x * ceiling x ^ 2) (ceiling t ^ 2 + 2 * ceiling t) t := by
    convert (hasDerivAt_id' t).mul (hc.pow 2) using 1
    norm_num [Pi.pow_apply]
    field_simp
  exact hd.inv (mul_ne_zero hp.ne' (pow_ne_zero _ (ceiling_pos ht).ne'))

theorem capSecond_le (ht : 1 < t) : capSecond t ≤ -1 / (t * ceiling t) ^ 2 := by
  have hp := zero_lt_one.trans ht
  have hc := ceiling_pos ht
  unfold capSecond
  field_simp
  linarith

theorem cap_dir {r : E → ℝ} (hr : ContDiffAt ℝ ∞ r x) (ht : 1 < r x) (u : E) :
    dir u (cap ∘ r) x = capSlope (r x) * dir u r x := by
  have h := (cap_derivative ht).comp_hasFDerivAt x (hr.differentiableAt (by simp)).hasFDerivAt
  rw [dir,h.fderiv]
  rfl

theorem cap_dir_two {r : E → ℝ} (hr : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y)
    (ht : 1 < r x) (u : E) :
    dir u (dir u (cap ∘ r)) x =
      capSecond (r x) * (dir u r x)^2 + capSlope (r x) * dir u (dir u r) x := by
  have hs := hr.self_of_nhds
  have he : dir u (cap ∘ r) =ᶠ[𝓝 x] (capSlope ∘ r) * dir u r := by
    filter_upwards [hr,hs.continuousAt.eventually (lt_mem_nhds ht)] with y hy hy'
    exact cap_dir hy hy' u
  have hd : ContDiffAt ℝ ∞ (dir u r) x :=
    (hs.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const
  have h := ((slope_derivative ht).comp_hasFDerivAt x
    (hs.differentiableAt (by simp)).hasFDerivAt).mul
      (hd.differentiableAt (by simp)).hasFDerivAt
  rw [dir, he.fderiv_eq, h.fderiv]
  simp only [dir, _root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp_apply]
  ring

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
