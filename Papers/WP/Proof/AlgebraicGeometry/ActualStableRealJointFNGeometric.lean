import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointFNOriginRetarget
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNParametrized

/-! A comparison using any smooth choice of twist origins on the actual cuffs. -/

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

variable (J : Identification g C) {m : ℕ} (W : (domains hr).FiniteCover m)
  (α : Fin m → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)

/-- Only the map from algebraic parameters to locally marked surfaces is prescribed. -/
def InCoordinates : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr (W.piece i).target,
    ∃ u : V → BorderedWP.MarkedClass P L, ContinuousAt u y ∧
      (∀ᶠ z in 𝓝 y, ∃ h, J.proj ((domains hr).curve (W.piece i).target (complexify _ z)) h =
        BorderedWP.forgetMarking P L (u z)) ∧
      ∀ b : WPSource.MappingClass P M, ∀ᶠ z in 𝓝 y,
        RegularAt g n (coordinates F C u b) (α i z) z

include O in
theorem chart_of_coordinates (h : J.InCoordinates hr F W α)
    (hl : SmoothLimit hr W α L) : ChartApproximation hr ν L := by
  apply J.chart_of_open hr F O W α _ hl
  intro a i y hy h'
  apply packet_of_parametrized F O a _ _ _ h'
  obtain ⟨u,hc,hu,hg⟩ := h i y hy
  refine ⟨u,hc,?_,hg⟩
  filter_upwards [hu,(smooth_open hr _).eventually_mem hy] with z hz hz'
  rw [points,J.point_eq hr F O hz']
  exact hz.choose_spec

end Identification

open WP.V5.Local.WPSource

def GeometricComparison (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (F : BorderedWP.ClassicalFNCoordinates (actualWPPants g n hr) L)
    (J : Identification g C) (m : ℕ) (W : (domains hr).FiniteCover m)
    (α : Fin m → V → Alt (WP.dimension g n) 2),
    J.InCoordinates hr F W α ∧ SmoothLimit hr W α L

theorem chart_geometric (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h : GeometricComparison hr L) :
    ChartApproximation hr (actualWPStableMeasure g n hr L hL) L := by
  obtain ⟨F,J,m,W,α,hc,hl⟩ := h
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold g n hr L hL
  exact J.chart_of_coordinates hr F O.retargetSamePhysicalCuffs W α hc hl

theorem positive_geometric (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → GeometricComparison hs L) :
    PositiveApproximation :=
  fun g n L hs hL hd => chart_geometric hs L hL (h g n L hs hL hd)

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
