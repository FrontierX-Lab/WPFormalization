import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRectangle

/-! A single measurable quotient on real coordinates computes every physical chart. -/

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

def quotient : V → BorderedWP.Moduli P L :=
  Function.extend (coords F) (BorderedWP.forgetMarking P L) fun _ =>
    BorderedWP.forgetMarking P L (F.chart.symm ⟨(fun _ => 1, fun _ => 0), fun _ => zero_lt_one⟩)

theorem quotient_measurable : Measurable (quotient F) :=
  (coords_measurable F).measurable_extend
    (BorderedWP.measurable_forgetMarking P L) measurable_const

theorem quotient_coords (x : BorderedWP.MarkedClass P L) :
    quotient F (coords F x) = BorderedWP.forgetMarking P L x :=
  (coords_measurable F).injective.extend_apply _ _ _

variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)

def region (a : ℕ) : Set V := coords F '' O.domain a

theorem region_measurable (a : ℕ) : MeasurableSet (region F O a) :=
  (coords_measurable F).measurableSet_image.mpr (O.domain_open a).measurableSet

theorem region_image (a : ℕ) :
    quotient F '' region F O a = BorderedWP.forgetMarking P L '' O.domain a := by
  rw [region, image_image]
  simp only [quotient_coords]

theorem physical_chart (a : ℕ) :
    ν.restrict (BorderedWP.forgetMarking P L '' O.domain a) =
      ((Nat.card (BorderedWP.actualStabilizer P L C (O.centre a)) : ℝ≥0∞))⁻¹ •
        (volume.restrict (region F O a)).map (quotient F) := by
  rw [O.measure_eq a, region, ← coords_map,
    Measure.map_map (quotient_measurable F) (coords_measurable F).measurable,
    show quotient F ∘ coords F = BorderedWP.forgetMarking P L from funext (quotient_coords F)]

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
