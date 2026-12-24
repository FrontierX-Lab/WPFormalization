import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNAreaChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSwap

/-! Physical quotient thresholds with explicit regularized forms and chart maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


open Pieces

namespace Identification

variable (J : Identification g C)
  (α : Index (families hr) → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)
local notation "Idx" => Index (families hr)
local notation "X₀" => BorderedWP.MarkedClass P L

variable {m : ℕ} (W : (domains hr).FiniteCover m)
local notation "k" i:max => Cutoff.target (FiniteCover.piece W i)
local notation "ξ" => (fun i : Fin m => α (k i))

attribute [local instance] measurableAlt borelAlt

open Surgery

theorem cut_area (N : SmoothCurves.Metrics hr) (H : Height hr)
    (h : J.RegularLoci hr F (N.curvature L)) (ha : J.GoodFibres hr F (N.curvature L))
    (hp : ∀ i, Measurable (J.point hr F O i))
    (hm : ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen hr (k i) →
      (N.gauge L H).AreaBound L (k i) p)
    {κ : Type} [Fintype κ] {μ : κ → BorderedWP.Moduli P L → ℝ} {δ : ℕ → κ → ℝ}
    (hμ : ∀ i, Measurable (μ i)) (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ)))
    (a : κ → ℝ) :
    Tendsto (fun j => ∑ i, ∫ z, mask a (δ j) μ (J.points hr F O W i z) *
      weightedDensity hr W (regular hr L ((N.gauge L H).truncate j)) i z)
      atTop (𝓝 (ν (retained a μ)).toReal) := by
  let U := N.gauge L H
  have hs : J.RegularLoci hr F (U.limit L) := by
    intro i y hy hn
    rw [N.limit_eq L H i hy] at hn
    obtain ⟨u, hc, hu, hg⟩ := h i y hy hn
    refine ⟨u, hc, hu, fun b => ?_⟩
    filter_upwards [hg b, (smooth_open hr i).mem_nhds hy] with z hz hs
    rw [N.limit_eq L H i hs]
    exact hz
  have ht : J.GoodFibres hr F (U.limit L) := by
    intro i
    filter_upwards [ha i] with z hz x hx y hy hd he
    rw [N.limit_eq L H i hy]
    exact hz x hx y hy hd he
  have hb (i : Fin m) : ∃ b : V → ℝ, Integrable b ∧ ∀ j, ∀ᵐ z : V,
      ‖weightedDensity hr W (regular hr L (U.truncate j)) i z‖ ≤ b z := by
    let u := W.normalized (comparisons hr) i
    obtain ⟨b, bh, hn, he⟩ := U.area_support L (W.piece i) (hm i)
    obtain ⟨c, hc⟩ := u.compactReal.exists_bound_of_continuousOn
      u.smoothReal.continuous.continuousOn
    refine ⟨_, bh.const_mul |c|, ?_⟩
    intro j
    filter_upwards [smooth_full hr (W.piece i)] with z hz
    rw [weighted_eq]
    by_cases he' : u.realWeight z = 0
    · rw [he', zero_mul, norm_zero]
      exact mul_nonneg (abs_nonneg _) (hn _)
    have hw : (W.piece i).realWeight z ≠ 0 := by
      intro hw
      apply he'
      change (W.piece i).realWeight z / _ = 0
      rw [hw, zero_div]
    rw [chart_density hr W _ _ _ hw, norm_mul]
    exact mul_le_mul ((hc _ (u.supportReal he')).trans (le_abs_self c))
      (he z (hz ((W.piece i).supportReal hw)) j) (norm_nonneg _) (abs_nonneg _)
  have hr' := J.regular_cut hr F O (U.limit L) W hs ht
    (fun i => U.limit_measurable L _) U.truncate (U.profile_tendsto W L) hb hμ hδ a
  have hv := tendsto_finsetSum Finset.univ fun i _ =>
    J.swap_point hr F O (U.limit L) W hp hs (fun i _ hx => U.regular_eq L i hx) hb δ hμ a i
  have hf := hv.add hr'
  simp only [Finset.sum_const_zero, zero_add, Finset.sum_sub_distrib, sub_add_cancel] at hf
  exact hf

end Identification

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
