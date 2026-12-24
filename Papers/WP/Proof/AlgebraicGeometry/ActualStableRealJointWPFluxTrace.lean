import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFluxTube

/-! The signed Levi trace controls the curvature and the squared norm of the connection. -/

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

open Physical.Liouville ContinuousAlternatingMap
local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)
local notation "Slots" => Fin (2 * WP.dimension g n)

variable {hr} {N : Scalar hr 0} {i : Index (families hr)}
  {x : RealModel (WP.dimension g n)}

theorem trace_formula (hx : x ∈ smoothOpen hr i) (u : V) :
    N.levi i x u (J₀ u) = -(4 * π)⁻¹ *
      (dir u (dir u (N.value i)) x + dir (J₀ u) (dir (J₀ u) (N.value i)) x) := by
  have hs := ((smooth_open hr i).eventually_mem hx).mono (N.smooth i)
  rw [levi_line hx, line_second hs, line_second hs]

theorem trace_sign (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x) (u : V) :
    dir u (dir u (N.value i)) x + dir (J₀ u) (dir (J₀ u) (N.value i)) x ≤ 0 := by
  have h := levi_nonneg hp u
  rw [trace_formula hx] at h
  exact nonpos_of_mul_nonneg_right h (neg_lt_zero.mpr (by positivity))

theorem slot_bound (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x) (u : V)
    {T : ℝ} (h : burden (N.value i) u (J₀ u) x ≤ T) :
    ‖N.slope i x u‖ ≤ (4 * π)⁻¹ * Real.sqrt T ∧
    N.levi i x u (J₀ u) ≤ (4 * π)⁻¹ * T := by
  have ht := trace_sign hx hp u
  have hs := burden_nonneg ht
  unfold burden at h
  constructor
  · change ‖(4 * π)⁻¹ * dir (J₀ u) (N.value i) x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ (4 * π)⁻¹ by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (hs.trans h),
      Real.norm_eq_abs, sq_abs]
    linarith only [h, ht, sq_nonneg (dir u (N.value i) x)]
  rw [trace_formula hx, neg_mul, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h, sq_nonneg (dir u (N.value i) x), sq_nonneg (dir (J₀ u) (N.value i) x)]

theorem energy_norm (hx : x ∈ smoothOpen hr i) (hp : N.Positive i x)
    {T : ℝ} (ht : 0 ≤ T) (h : ∀ k : Slots,
      burden (N.value i) (unitVector k) (J₀ (unitVector k)) x ≤ T) :
    ‖N.metrics.curvature 0 i x‖ ≤ (2 * d₀ : ℕ) * ((2 * d₀ : ℕ) * (4 * π)⁻¹) * T ∧
    ‖(N.metrics.connections.potential 0).form i x‖ ^ 2 ≤
      ((2 * d₀ : ℕ) * (4 * π)⁻¹) ^ 2 * T := by
  have hk (k : Slots) := slot_bound hx hp _ (h k)
  let A := ContinuousLinearMap.id ℝ V
  constructor
  · rw [mul_assoc, mul_assoc]
    apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [Fin.prod_univ_two, show v = ![v 0, v 1] by funext j; fin_cases j <;> rfl,
      N.curvature_apply i hx]
    exact matrix_bound hx hp A (B := (4 * π)⁻¹ * T) (fun k => (hk k).2) (v 0) (v 1)
  rw [← Real.sq_sqrt ht, ← mul_pow, mul_assoc, N.connection_eq i hx]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Fin.prod_univ_one, dc_apply]
  exact coordinate_bound (slopeMap A N i x) (B := (4 * π)⁻¹ * Real.sqrt T)
    (fun k => (hk k).1) (v 0)

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
