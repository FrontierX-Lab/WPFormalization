import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreRatioLimit

/-! The scaled area, including the smooth reference curvature, has a finite cusp limit. -/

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


open Physical.Liouville

def radialScale (z : ℂ) := (‖z‖ * Real.log ‖z‖) ^ 2

theorem radial_zero : ContinuousAt radialScale 0 ∧ radialScale 0 = 0 := by
  refine ⟨((Real.continuous_mul_log.comp continuous_norm).pow 2).continuousAt, ?_⟩
  simp [radialScale]

theorem scaled_area {φ : ℂ → ℝ} (h : CompleteCusp φ 0) :
    Tendsto (fun z => radialScale z * Real.exp (φ z))
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2)) := by
  have ht := (cusp_correction h).rexp.div_const 2
  rw [Real.exp_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    (CuspCoordinate.shift_limit (0 : ℂ)).eventually (eventually_lt_atBot 0)] with z hz hl
  rw [sub_zero] at hl
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [cuspModel, sub_zero, show φ z - (-Real.log 2 - 2 * Real.log ‖z‖ -
      2 * Real.log (Real.log ‖z‖)) =
      Real.log 2 + Real.log (‖z‖ ^ 2) + Real.log ((Real.log ‖z‖) ^ 2) + φ z by
        rw [Real.log_pow, Real.log_pow]
        push_cast
        ring,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log (sq_pos_of_pos hn), Real.exp_log (sq_pos_of_ne_zero hl.ne), radialScale]
  ring

theorem scaled_vertical {φ a w : ℂ → ℝ} (hp : CompleteCusp φ 0)
    (ha : ContinuousAt a 0) (hw : ContinuousAt w 0) :
    Tendsto (fun z => radialScale z * (w z * (a z + Real.exp (φ z) / π)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (w 0 * (1 / 2 / π))) := by
  have hm := (radial_zero.1.mul ha).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  rw [Pi.mul_apply, radial_zero.2, zero_mul] at hm
  have hi := (hw.tendsto.mono_left nhdsWithin_le_nhds).mul
    (hm.add ((scaled_area hp).div_const π))
  rw [zero_add] at hi
  apply hi.congr'
  filter_upwards with z
  change w z * (radialScale z * a z + radialScale z * Real.exp (φ z) / π) = _
  ring

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
