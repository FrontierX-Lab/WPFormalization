import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ActualPantsPeripheralIsotropy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTrinionDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointChartPoint

/-! Chart approximation of the physical three-holed sphere, for all nonnegative lengths. -/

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


open WP.V5.Local.Statements WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP.TraceCoordinates
local notation "r₀" => (show 2 < 2 * 0 + 3 from by decide)

theorem trinion_approximation (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ChartApproximation r₀ (actualWPStableMeasure 0 3 r₀ L hL) L := by
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold 0 3 r₀ L hL
  let F := actualWPStableFN 0 3 r₀ L hL
  let P := actualWPPeripheral 0 3 r₀
  have _ : IsEmpty (Fin (pantsDimension 0 3)) := by
    rw [show pantsDimension 0 3 = 0 by decide]
    infer_instance
  have _ : Subsingleton (FNCoordinateSpace 0 3) := by unfold FNCoordinateSpace; infer_instance
  have _ : Subsingleton (BorderedWP.MarkedClass P L) :=
    ⟨fun x y => F.chart.injective (Subsingleton.elim _ _)⟩
  have hs : Function.Surjective (BorderedWP.forgetMarking P L) := by
    intro y
    obtain ⟨r,rfl⟩ := Quot.exists_rep y
    exact ⟨BorderedWP.toMarkedClass r,rfl⟩
  let _ : Subsingleton (BorderedWP.Moduli P L) :=
    ⟨fun x y => by
      obtain ⟨a,rfl⟩ := hs x
      obtain ⟨b,rfl⟩ := hs y
      exact congrArg _ (Subsingleton.elim a b)⟩
  let _ := finiteType r₀
  let _ := actual_compact r₀
  let U := Pieces.compactCover (comparisons r₀)
  apply chart_of_point r₀ (BorderedWP.forgetMarking P L (O.centre 0)) _ L U
  · intro j z
    rw [trinion_density]
    exact (U.normalized (comparisons r₀) j).nonneg _
  rw [trinion_density_sum,ENNReal.ofReal_one]
  exact actual_pants_orbifold_mass_one_of_labelled_peripherals _ O

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
