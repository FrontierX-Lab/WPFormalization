import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftBarrier

/-! Gluing a potential to its exterior quadratic comparison across a punctured set. -/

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

open Classical in
def softPatch (U : Set E) (f q : E → ℝ) :=
  U.piecewise (softMin f q) (fun y => q y + (1 - ramp 1))

variable {U : Set E} {q : E → ℝ}

omit [NormedSpace ℝ E] in
theorem soft_inside (ho : IsOpen U) (hx : x ∈ U) :
    softPatch U f q =ᶠ[𝓝 x] softMin f q := by
  classical
  filter_upwards [ho.eventually_mem hx] with y hy
  exact piecewise_eq_of_mem _ _ _ hy

omit [NormedSpace ℝ E] in
theorem soft_outside (h : ∀ᶠ y in 𝓝 x, y ∈ U → q y + 1 ≤ f y) :
    softPatch U f q =ᶠ[𝓝 x] fun y => q y + (1 - ramp 1) := by
  classical
  filter_upwards [h] with y hy
  by_cases h' : y ∈ U
  · exact (piecewise_eq_of_mem _ _ _ h').trans (softMin_right (hy h'))
  exact piecewise_eq_of_notMem _ _ _ h'

theorem soft_global (ho : IsOpen U) (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ f y)
    (hq : ContDiff ℝ ∞ q)
    (hb : ∀ y ∉ U, ∀ᶠ z in 𝓝 y, z ∈ U → q z + 1 ≤ f z) :
    ContDiff ℝ ∞ (softPatch U f q) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact (softMin_smooth (hf y hy) (hq.contDiffAt (x := y))).congr_of_eventuallyEq
      (soft_inside ho hy)
  exact (hq.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq (soft_outside (hb y hy))

theorem soft_nonpositive (ho : IsOpen U) (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ f y)
    (hq : ContDiff ℝ ∞ q)
    (hb : ∀ y ∉ U, ∀ᶠ z in 𝓝 y, z ∈ U → q z + 1 ≤ f z)
    (u v : E) (h : x ∈ U → planeTrace f u v x ≤ 0) (k : planeTrace q u v x ≤ 0) :
    planeTrace (softPatch U f q) u v x ≤ 0 := by
  by_cases hx : x ∈ U
  · rw [planeTrace_congr (soft_inside ho hx)]
    exact softMin_trace (hf x hx) hq.contDiffAt u v (h hx) k
  rw [planeTrace_congr (soft_outside (hb x hx)),planeTrace_shift _ hq.contDiffAt]
  exact k

omit [NormedSpace ℝ E] in
theorem soft_support {K : Set E}
    (h : ∀ y ∉ K, ∀ᶠ z in 𝓝 y, z ∈ U → q z + 1 ≤ f z) :
    tsupport (softPatch U f q - fun y => q y + (1 - ramp 1)) ⊆ K := by
  intro y hy
  by_contra hn
  rw [tsupport,mem_closure_iff_frequently] at hy
  obtain ⟨z,hz,he⟩ := (hy.and_eventually (soft_outside (h y hn))).exists
  exact hz (sub_eq_zero.mpr he)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
