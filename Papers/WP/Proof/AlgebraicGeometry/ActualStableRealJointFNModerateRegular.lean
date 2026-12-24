import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegularChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNModerateComparison

/-! Moderate curvature estimates suffice even when the marking map has critical points. -/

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
local notation "Idx" => Index (families hr)
local notation "X₀" => BorderedWP.MarkedClass P L

variable {m : ℕ} (W : (domains hr).FiniteCover m)
local notation "k" i:max => Cutoff.target (FiniteCover.piece W i)

include O in
theorem moderate_regular (N : SmoothCurves.Metrics hr)
    (h : J.RegularLoci hr F (N.curvature L)) (ha : J.GoodFibres hr F (N.curvature L))
    (hm : ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen hr (k i) →
      N.Moderate L (k i) p) : ChartApproximation hr ν L := by
  obtain ⟨T,hT,hD⟩ := Poincare.Test.exists_positive hr W
  let H := Poincare.Test.height hr T hT
  apply J.chart_regular hr F O ((N.gauge L H).limit L) W
  · intro i y hy hn
    rw [N.limit_eq L H i hy] at hn
    obtain ⟨u,hc,hu,hg⟩ := h i y hy hn
    refine ⟨u,hc,hu,fun b => ?_⟩
    filter_upwards [hg b,(smooth_open hr i).mem_nhds hy] with z hz hs
    rw [N.limit_eq L H i hs]
    exact hz
  · intro i
    filter_upwards [ha i] with z hz x hx y hy ht he
    rw [N.limit_eq L H i hy]
    exact hz x hx y hy ht he
  apply (N.gauge L H).bounded_limit L W
  intro i p hp hn
  exact N.bounded L H (k i) ((W.piece i).inside hp)
    (N.cusp_of_logBounds L H _ p (N.log_of_moderate L T hT (k i) p
      ((W.piece i).inside hp) (hD i p hp) (hm i p hp hn)))

end Identification

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
