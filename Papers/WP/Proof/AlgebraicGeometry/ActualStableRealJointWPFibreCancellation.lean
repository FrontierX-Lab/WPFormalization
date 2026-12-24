import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreOldJet

/-! The simple zero of the moving frame cancels the leading logarithmic divergence. -/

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

theorem cusp_correction {φ : ℂ → ℝ} (h : CompleteCusp φ 0) :
    Tendsto (fun z => φ z - cuspModel 0 z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨_, _, hq, he⟩ := h
  exact hq.cusp_limit.congr' (he.symm.sub EventuallyEq.rfl)

theorem cancel_cusp (d a z : ℂ) (φ m : ℝ) (hd : d ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) :
    Real.log (Complex.normSq (d / (a * z)) / (2 * Real.exp φ)) - Real.log m -
        2 * Real.log (Real.log ‖z‖) =
      Real.log (Complex.normSq (d / a)) - Real.log m - (φ - cuspModel 0 z) := by
  have hs := (Complex.normSq_pos.mpr (div_ne_zero hd ha)).ne'
  have ht := (Complex.normSq_pos.mpr hz).ne'
  rw [← div_div d a z, map_div₀, Real.log_div (div_ne_zero hs ht) (by positivity),
    Real.log_div hs ht, Real.log_mul (by norm_num) (by positivity), Real.log_exp,
    Complex.normSq_eq_norm_sq z, Real.log_pow, cuspModel, sub_zero]
  push_cast
  ring

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
