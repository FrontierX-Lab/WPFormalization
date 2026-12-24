import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNCuspMetrics

/-! Positive-dimensional physical approximation from Hermitian metrics and nodal cusp estimates. -/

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



variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


namespace Identification

variable (J : Identification g C) {m : ℕ} (W : (domains hr).FiniteCover m)
  (α : Fin m → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)


include O in
theorem chart_of_metrics (N : SmoothCurves.Metrics hr) (H : Height hr)
    (h : J.InCoordinates hr F W (fun i => N.curvature L (W.piece i).target))
    (hb : ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen hr (W.piece i).target →
      N.Cusp L H (W.piece i).target p) : ChartApproximation hr ν L := by
  apply J.chart_of_cusp hr F O W (N.gauge L H)
  · intro i x hx
    obtain ⟨u,hc,hu,hg⟩ := h i x hx
    refine ⟨u,hc,hu,fun b => ?_⟩
    filter_upwards [hg b,(smooth_open hr _).mem_nhds hx] with y hy hs
    rw [Gauge.profile,N.limit_eq L H _ hs]
    exact hy
  intro i p hp hs
  exact N.bounded L H (W.piece i).target ((W.piece i).inside hp) (hb i p hp hs)

end Identification

open WP.V5.Local.WPSource

/-- The fixed-length slice is tested using only the actual lines over smooth curves. -/
def MetricComparison (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (F : BorderedWP.ClassicalFNCoordinates (actualWPPants g n hr) L)
    (J : Identification g C) (m : ℕ) (W : (domains hr).FiniteCover m)
    (N : SmoothCurves.Metrics hr) (H : Height hr),
    J.InCoordinates hr F W (fun i => N.curvature L (W.piece i).target) ∧
      ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen hr (W.piece i).target →
        N.Cusp L H (W.piece i).target p

theorem chart_metric (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (h : MetricComparison hr L) :
    ChartApproximation hr (actualWPStableMeasure g n hr L hL) L := by
  obtain ⟨F,J,m,W,N,H,hc,hl⟩ := h
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold g n hr L hL
  exact J.chart_of_metrics hr F O.retargetSamePhysicalCuffs W N H hc hl

theorem positive_metric (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → MetricComparison hs L) :
    PositiveApproximation :=
  fun g n L hs hL hd => chart_metric hs L hL (h g n L hs hL hd)

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
