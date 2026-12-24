import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTracksBound

/-! The angular correction converges in integral across all uncut degenerations. -/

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


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀

open Surgery




theorem tracks_mass (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : UniformPerturbations N H w)
    {a : ℝ} (ha : 0 < a) (μ : V → ℝ) (θ : V → Alt d₀ 1) (A : V → Alt d₀ 2)
    (ht : ∀ x ∈ smoothPart hr w, BandActive a μ θ A x)
    (hv : ∀ᵐ x, x ∈ smoothPart hr w → Tracks a μ θ A (N.metrics.curvature 0 w.target x) x)
    (δ : ℕ → V → ℝ)
    (hp : ∀ x ∈ smoothPart hr w, ∀ j, 0 < δ j x ∧ ContDiffAt ℝ ∞ (δ j) x)
    (hl : ∀ x ∈ smoothPart hr w, Tendsto (fun j => δ j x) atTop (𝓝[>] (0 : ℝ)))
    {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ x ∈ smoothPart hr w, ∀ j, δ j x * Surgery.angleSize a μ θ A x ≤ a ∧
      ‖fderiv ℝ (δ j) x‖ * Surgery.angleSize a μ θ A x ≤ C) :
    let Ω := N.metrics.curvature 0 w.target
    Tendsto (fun j => ∫ x, w.realWeight x * liouville (Ω x + turn a μ (δ j) θ A x)) atTop
      (𝓝 (∫ x, {x | a ≤ μ x}.indicator (fun y => w.realWeight y * liouville (Ω y)) x)) := by
  intro Ω
  obtain ⟨D, hD, hd⟩ := slope_bound
  obtain ⟨B, hB, hb⟩ := factor_bound
  obtain ⟨b, hi, hn, he⟩ := h (a + 2 * D * C) (by positivity)
  obtain ⟨c, hw⟩ := w.compactReal.exists_bound_of_continuousOn w.smoothReal.continuous.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun x => |c| * ((B + 2) * b x))
    (fun j => turn_measurable N H w ht (fun x hx => hp x hx j))
    ((hi.const_mul (B + 2)).const_mul |c|) ?_ ?_
  · intro j
    filter_upwards [smooth_full hr w, hv] with x hx hv'
    by_cases hw' : w.realWeight x = 0
    · rw [hw', zero_mul, norm_zero]
      have := hn x
      positivity
    have hs := hx (w.supportReal hw')
    rw [norm_mul]
    refine mul_le_mul ((hw x hs.1).trans (le_abs_self c)) ?_ (norm_nonneg _) (abs_nonneg _)
    refine (hv' hs).bound (hp x hs j).2 (hp x hs j).1 ha hC hD hB hd hb (hq x hs j).1 (hq x hs
      j).2 (hn x) ?_
    obtain ⟨k, hk⟩ := ((N.metrics.gauge 0 H).regular_eq 0 w.target hs.2).exists
    rw [(N.metrics.limit_eq 0 H _ hs.2).symm.trans hk.symm]
    exact he x hs k
  filter_upwards [smooth_full hr w, hv] with x hx hv'
  apply tendsto_nhds_of_eventually_eq
  by_cases hw' : w.realWeight x = 0
  · filter_upwards with j
    simp only [hw', Set.indicator, zero_mul, ite_self]
  have hs := hx (w.supportReal hw')
  rcases le_or_gt a (μ x) with h | h
  · filter_upwards with j
    rw [indicator_of_mem (show x ∈ {x | a ≤ μ x} from h), turn_zero θ A (hp x hs j).1 h,
      add_zero]
  filter_upwards [(hl x hs).eventually (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr h)))] with j hj
  have ha' : μ x + δ j x < a := by linarith [show δ j x < _ from hj]
  rw [indicator_of_notMem (show x ∉ {x | a ≤ μ x} from not_le.mpr h),
    (hv' hs).inner (hp x hs j).2 (hp x hs j).1 ha', mul_zero]


end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
