import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNEnvelope

/-! Positive-dimensional approximation via a gauge on smooth curves with pointwise frame bounds. -/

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


namespace Identification

variable (J : Identification g C) {m : ℕ} (W : (domains hr).FiniteCover m) (U : Gauge hr)

include O in
theorem chart_of_bounds (hν : ν univ ≠ ⊤) (h : J.InCoordinates hr F W (U.profile W L))
    (hc : ∀ i, U.Controlled L (W.piece i)) : ChartApproximation hr ν L :=
  J.chart_of_coordinates hr F O W _ h
    (U.smooth_limit W L hc (J.integrable hr F O W _ h (U.profile_measurable W L) hν))

end Identification

open WP.V5.Local.WPSource

/-- There is no limiting-measure or approximation assumption in this test. -/
def ControlledComparison (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (F : BorderedWP.ClassicalFNCoordinates (actualWPPants g n hr) L)
    (J : Identification g C) (m : ℕ) (W : (domains hr).FiniteCover m) (U : Gauge hr),
    J.InCoordinates hr F W (U.profile W L) ∧ ∀ i, U.Controlled L (W.piece i)

theorem controlled_chart (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h : ControlledComparison hr L) :
    ChartApproximation hr (actualWPStableMeasure g n hr L hL) L := by
  obtain ⟨F,J,m,W,U,hd,hc⟩ := h
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold g n hr L hL
  exact J.chart_of_bounds hr F O.retargetSamePhysicalCuffs W U (finite hr L hL) hd hc

theorem positive_controlled (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → ControlledComparison hs L) :
    PositiveApproximation :=
  fun g n L hs hL hd => controlled_chart hs L hL (h g n L hs hL hd)

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
