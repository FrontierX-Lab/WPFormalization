import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftPatch

/-! Quadratic comparison at the exterior and exact agreement off the pole. -/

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

variable {U K : Set E} {t q : E → ℝ}

omit [NormedSpace ℝ E] in
theorem pole_compare {B c : ℝ} (hc : 0 < c) (hb : ∀ z ∈ U, -B ≤ f z)
    (hq : ContinuousAt q x) (ht : Tendsto t (𝓝[U] x) atTop) :
    ∀ᶠ z in 𝓝 x, z ∈ U → q z + 1 ≤ f z + c * t z := by
  have he := ht.eventually (eventually_ge_atTop ((q x + 2 + B) / c))
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he,hq.eventually (gt_mem_nhds (lt_add_one _))] with z hz hz' hu
  have hl := (div_le_iff₀ hc).mp (hz hu)
  change q z < q x + 1 at hz'
  nlinarith only [hb z hu,hz',hl]

omit [NormedSpace ℝ E] in
theorem outside_compare {B c : ℝ} (hc : 0 < c) (hk : IsClosed K)
    (hb : ∀ z ∈ U, -B ≤ f z) (ht : ∀ z ∈ U, 0 ≤ t z)
    (hq : ∀ z ∈ U, z ∉ K → q z + 1 ≤ -B) (hx : x ∉ K) :
    ∀ᶠ z in 𝓝 x, z ∈ U → q z + 1 ≤ f z + c * t z := by
  filter_upwards [hk.isOpen_compl.eventually_mem hx] with z hz hu
  exact ((hq z hu hz).trans (hb z hu)).trans (le_add_of_nonneg_right (mul_nonneg hc.le (ht z hu)))

theorem soft_eventual {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ho : IsOpen U)
    (hx : x ∈ U) (hf : ContDiffAt ℝ ∞ f x) (ht : ContDiffAt ℝ ∞ t x)
    (hq : ContDiffAt ℝ ∞ q x) (hl : f x < q x) :
    ∀ᶠ j in atTop, softPatch U (fun y => f y + a j * t y) q =ᶠ[𝓝 x]
      fun y => f y + a j * t y := by
  have h : Tendsto (fun j => f x + a j * t x) atTop (𝓝 (f x)) := by
    simpa using (ha.mul_const (t x)).const_add (f x)
  filter_upwards [h.eventually (gt_mem_nhds hl)] with j hj
  refine (soft_inside ho hx).trans ?_
  have h' := (hf.continuousAt.add (ht.continuousAt.const_mul (a j))).eventually_lt
    hq.continuousAt hj
  filter_upwards [h'] with y hy
  exact softMin_left hy.le

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
