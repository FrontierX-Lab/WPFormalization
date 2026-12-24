import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNObjects

/-! Obtaining chart approximation directly from the geometric identification on smooth points. -/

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

theorem chart_of_open (h : Uniformizes F O (J.points hr F O W) α
      (fun i => smoothOpen hr (W.piece i).target))
    (hl : SmoothLimit hr W α L) : ChartApproximation hr ν L := by
  have hm := measurable_of_packets F O (J.points hr F O W) α _
    (fun i => (smooth_open hr (W.piece i).target).measurableSet) h
    (BorderedWP.forgetMarking P L (O.centre 0)) (fun _ _ hy => J.point_off hr F O hy)
  refine chart_symplectic hr F O W hm ?_ hl
  refine compares_of_markings hr F O W _ α _ hm (fun i => smooth_measurable hr (W.piece i))
    (fun i => inter_subset_left) ?_ (J.classified hr F O W) ?_
  · intro i
    filter_upwards [smooth_full hr (W.piece i)] with y hy h'
    exact hy ((W.normalized (comparisons hr) i).supportReal h')
  intro a i y hy h'
  exact h a i y hy.2 h'

end Identification

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
