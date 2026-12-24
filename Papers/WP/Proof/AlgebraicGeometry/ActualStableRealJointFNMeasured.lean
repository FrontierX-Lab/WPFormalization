import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegistration

/-! Full physical quotient measure from compatible branches with local Jacobian one. -/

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


variable {m : ℕ} (W : (domains hr).FiniteCover m)
  {π : Fin m → RealModel (WP.dimension g n) → BorderedWP.Moduli P L}
  {δ : Fin m → RealModel (WP.dimension g n) → ℝ}

def Registered (π : Fin m → V → BorderedWP.Moduli P L) (δ : Fin m → V → ℝ) : Prop :=
  ∀ a, Nonempty (Registration (comparisons hr) W (region F O a) (quotient F) π δ
    (BorderedWP.actualStabilizer P L C (O.centre a)))

theorem measured (hπ : ∀ i, Measurable (π i)) (hδ : ∀ i, Measurable (δ i))
    (h : Registered hr F O W π δ) :
    ν = push π (weighted (comparisons hr) W δ) := by
  apply Measure.ext_of_iUnion_eq_univ O.cover
  intro a
  obtain ⟨U⟩ := h a
  let _ := O.stabilizer_finite a
  have hI : MeasurableSet (quotient F '' region F O a) := by
    rw [region_image]
    exact O.image_measurable a
  have e := U.measure (quotient_measurable F) hπ hδ (region_measurable F O a) hI
  rw [region_image] at e
  exact (physical_chart F O a).trans e.symm

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
