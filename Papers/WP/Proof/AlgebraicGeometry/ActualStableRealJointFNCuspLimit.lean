import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNCompactEnvelope
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNInteriorMetrics

/-! Uniform integrability from local coordinate estimates at the nodal locus. -/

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

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


namespace Gauge

variable {hr} (G : Gauge hr) (L : Fin n → ℝ) {m : ℕ} (W : (domains hr).FiniteCover m)

theorem bounded_limit (h : ∀ i, ∀ p ∈ (W.piece i).realSupport,
    p ∉ smoothOpen hr (W.piece i).target → G.BoundedCoordinates L (W.piece i).target p) :
    SmoothLimit hr W (G.profile W L) L := by
  refine ⟨fun i => G.limit_measurable L _,G.truncate,G.profile_tendsto W L,?_⟩
  intro i
  let u := W.normalized (comparisons hr) i
  obtain ⟨b,hb,hn,he⟩ := G.support_envelope L (W.piece i) (h i)
  obtain ⟨c,hc⟩ := u.compactReal.exists_bound_of_continuousOn u.smoothReal.continuous.continuousOn
  refine ⟨_,hb.const_mul |c|,?_⟩
  intro j
  filter_upwards [smooth_full hr (W.piece i)] with z hz
  rw [weighted_eq]
  by_cases he' : u.realWeight z = 0
  · rw [he',zero_mul,norm_zero]
    exact mul_nonneg (abs_nonneg _) (hn _)
  have hw : (W.piece i).realWeight z ≠ 0 := by
    intro hw
    apply he'
    change (W.piece i).realWeight z / _ = 0
    rw [hw,zero_div]
  rw [chart_density hr W _ _ _ hw,norm_mul]
  exact mul_le_mul ((hc _ (u.supportReal he')).trans (le_abs_self c))
    (he z (hz ((W.piece i).supportReal hw)) j) (norm_nonneg _) (abs_nonneg _)

end Gauge


variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


namespace Identification

variable (J : Identification g C) {m : ℕ} (W : (domains hr).FiniteCover m)
  (α : Fin m → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)


include O in
theorem chart_of_cusp (U : Gauge hr) (h : J.InCoordinates hr F W (U.profile W L))
    (hb : ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen hr (W.piece i).target →
      U.BoundedCoordinates L (W.piece i).target p) : ChartApproximation hr ν L :=
  J.chart_of_coordinates hr F O W _ h (U.bounded_limit L W hb)

end Identification
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
