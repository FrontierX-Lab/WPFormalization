import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFluxPoint

/-! A smooth minimum with affine tails for local scalar potentials. -/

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
  {f g₁ : E → ℝ} {x : E}

open Real (smoothTransition)
open intervalIntegral

def ramp (s : ℝ) := ∫ t in (0 : ℝ)..s, smoothTransition t

theorem ramp_deriv (s : ℝ) : HasDerivAt ramp (smoothTransition s) s := by
  have h := Real.smoothTransition.continuous
  exact integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (ramp_deriv s).differentiableAt,?_⟩
  rw [show deriv ramp = smoothTransition from funext fun s => (ramp_deriv s).deriv]
  exact Real.smoothTransition.contDiff

theorem ramp_left {s : ℝ} (hs : s ≤ 0) : ramp s = 0 := by
  have h : EqOn smoothTransition (fun _ => 0) (uIcc 0 s) := by
    rw [uIcc_of_ge hs]
    exact fun _ ht => Real.smoothTransition.zero_of_nonpos ht.2
  rw [ramp,integral_congr h]
  simp

theorem ramp_right {s : ℝ} (hs : 1 ≤ s) : ramp s = ramp 1 + (s - 1) := by
  have hc := Real.smoothTransition.continuous
  have h : EqOn smoothTransition (fun _ => 1) (uIcc 1 s) := by
    rw [uIcc_of_le hs]
    exact fun _ ht => Real.smoothTransition.one_of_one_le ht.1
  unfold ramp
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 s), integral_congr h]
  simp

def softMin (f q : E → ℝ) (z : E) := f z - ramp (f z - q z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem softMin_left {q : E → ℝ} (h : f x ≤ q x) : softMin f q x = f x := by
  rw [softMin,ramp_left (sub_nonpos.mpr h),sub_zero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem softMin_right {q : E → ℝ} (h : q x + 1 ≤ f x) :
    softMin f q x = q x + (1 - ramp 1) := by
  rw [softMin,ramp_right (by linarith : 1 ≤ f x - q x)]
  ring

theorem softMin_smooth {q : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hq : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (softMin f q) x :=
  hf.sub (ramp_smooth.contDiffAt.comp x (hf.sub hq))

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
