import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegularRegistration

/-! Actual measure charts from the smooth limit, allowing a singular Jacobian. -/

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

include O in
theorem chart_regular (h : J.RegularLoci hr F α) (ha : J.GoodFibres hr F α)
    (hl : SmoothLimit hr W (ξ) L) : ChartApproximation hr ν L := by
  obtain ⟨hα,η,ht,hb⟩ := hl
  apply chart hr F O W (J.regular_measurable hr F O α W h)
    (δ := derivativeDensity ξ) (fun i =>
      (liouville_continuous (WP.dimension g n)).measurable.comp (hα i))
    (J.regular_registration hr F O α W h ha) η _ hb
  intro i
  filter_upwards [ht i] with z hz hw
  simp_rw [fun Ω => chart_density hr W Ω i z hw]
  exact ((liouville_continuous _).continuousAt.tendsto).comp (hz hw)

end Identification

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
